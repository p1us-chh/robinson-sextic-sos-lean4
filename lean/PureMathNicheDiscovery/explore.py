"""Reconstruct and test the rational quadratic multiplier cone of the Robinson sextic.

Run with `uv run python lean/PureMathNicheDiscovery/explore.py`.
"""

from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import sys

import cvxpy as cp
import numpy as np
import sympy as sp
from sympy.solvers.diophantine.diophantine import sum_of_four_squares

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from sos_toolkit import exact_sos_from_gram, rationalize_matrix


x, y, z = variables = sp.symbols("x y z")
a, b, c, d, e, f = parameters = sp.symbols("a b c d e f")
quadratic = a*x**2 + b*y**2 + c*z**2 + 2*(d*y*z + e*z*x + f*x*y)
coefficient_matrix = sp.Matrix([[a, f, e], [f, b, d], [e, d, c]])
robinson = (
    sum(v**6 for v in variables)
    - sum(v**4*w**2 for v in variables for w in variables if v != w)
    + 3*x**2*y**2*z**2
)
trace = a + b + c
discriminant = trace**2 - 2*(coefficient_matrix**2).trace()


def exponents(degree):
    return [(i, j, degree-i-j) for i in range(degree, -1, -1)
            for j in range(degree-i, -1, -1)]


def reconstruct_gram():
    # A sum of rational squares vanishing at a real point forces each summand to vanish.
    points = [p for p in product((0, 1, -1), repeat=3)
              if sum(v != 0 for v in p) >= 2 and next(v for v in p if v) == 1]
    assert len(points) == 10
    assert all(robinson.subs(dict(zip(variables, p))) == 0 for p in points)
    quartics = sp.Matrix([x**i * y**j * z**k for i, j, k in exponents(4)])
    evaluation = sp.Matrix.vstack(*(quartics.subs(dict(zip(variables, p))).T for p in points))
    basis = sp.Matrix([sp.factor(v.dot(quartics)) for v in evaluation.nullspace()])
    assert evaluation.rank() == 10 and len(basis) == 5

    pairs = list(combinations_with_replacement(range(len(basis)), 2))
    products = [sp.Poly((1 if i == j else 2)*basis[i]*basis[j], *variables) for i, j in pairs]
    target = sp.Poly(quadratic * robinson, *variables)
    powers = exponents(8)
    design = sp.Matrix([[p.coeff_monomial(m) for p in products] for m in powers])
    rhs = sp.Matrix([target.coeff_monomial(m) for m in powers])
    assert design.shape == (45, 15) and design.rank() == 15
    entries, free = design.gauss_jordan_solve(rhs)
    assert free.rows == 0
    gram = sp.zeros(len(basis))
    for (i, j), value in zip(pairs, entries):
        gram[i, j] = gram[j, i] = value
    assert sp.expand(basis.dot(gram*basis) - target.as_expr()) == 0
    assert sp.expand(4*gram.det(method="domain-ge") - coefficient_matrix.det()*discriminant) == 0

    # Identify the quadratic form on the five quartic coefficients with Saunderson's
    # trace-zero symmetric-matrix pencil. This check is symbolic in all six parameters.
    u, v, w, s, t = coordinates = sp.Matrix(sp.symbols("u v w s t"))
    traceless = sp.Matrix([[t, u, -v], [u, w-t, s], [-v, s, -w]])
    transformed = trace*sp.eye(3) - 2*coefficient_matrix
    assert sp.expand(2*coordinates.dot(gram*coordinates) - (transformed*traceless**2).trace()) == 0
    assert sp.expand((transformed.trace()**2 - (transformed**2).trace())/2 - discriminant) == 0
    print("Ten-point evaluation rank 10/15; quartic-product coefficient rank 15/15.")
    print("Quartic basis:", list(basis))
    print("Unique Gram matrix:", gram)
    print("Polynomial identity and 4 det(G) = det(Q) ((tr Q)^2 - 2 tr(Q^2)) verified.")
    print("Trace-zero matrix pencil identity verified in five coordinates and six parameters.")
    return basis, gram


def check_lattice(gram):
    # Twice the pencil has integral entries. All principal minors test PSD, including
    # singular matrices for which leading-minor tests alone would give false positives.
    indices = range(gram.rows)
    doubled = 2*gram
    minors = [doubled.extract(s, s).det(method="domain-ge")
              for size in range(1, gram.rows + 1) for s in combinations(indices, size)]
    evaluate_minors = sp.lambdify(parameters, minors, modules="math", cse=True)
    evaluate_conditions = sp.lambdify(parameters, (trace, discriminant), modules="math")

    def gram_is_psd(values):
        return min(evaluate_minors(*values)) >= 0

    accepted = 0
    tested = 0
    for diagonal in product(range(-1, 4), repeat=3):
        for mixed in product(range(-2, 3), repeat=3):
            values = diagonal + mixed
            feasible = gram_is_psd(values)
            assert feasible == (min(evaluate_conditions(*values)) >= 0), values
            tested += 1
            accepted += feasible
    print(f"All {tested} six-coefficient grid tests agree, with {accepted} feasible.")

    counts = []
    for n in range(1, 8):
        # Each mixed coefficient occurs in a principal 2-by-2 block with diagonal (n,n).
        count = sum(gram_is_psd((n, n, n) + mixed)
                    for mixed in product(range(-n, n+1), repeat=3))
        counts.append(count)
    print("Equal-diagonal integral slice, n = 1,...,7:", counts)
    print("Minus the origin:", [count - 1 for count in counts])
    print("First differences:", [q - p for p, q in zip(counts, counts[1:])])

    def ball_count(m):
        bound = isqrt(m)
        return sum(i*i + j*j + k*k <= m
                   for i, j, k in product(range(-bound, bound+1), repeat=3))

    radii = [3*n*n//4 for n in range(1, 8)]
    assert counts == [ball_count(m) for m in radii]
    print("Ball counts at squared radii", radii, "agree; OEIS control:", [ball_count(m) for m in range(7)])


def check_boundary(basis, gram):
    # On diag(Q)=(2,2,2) take Q_yz=Q_zx=Q_xy=t. Optimize without using the trace test.
    centre = gram.subs(dict(zip(parameters, (2, 2, 2, 0, 0, 0))))
    step = gram.subs(dict(zip(parameters, (0, 0, 0, 1, 1, 1))))
    t = cp.Variable()
    pencil = np.array(centre, dtype=float) + t*np.array(step, dtype=float)
    for direction in (-1, 1):
        problem = cp.Problem(cp.Maximize(direction*t), [pencil >> 0])
        problem.solve(solver=cp.CLARABEL)
        assert problem.status == cp.OPTIMAL and abs(t.value - direction) < 1e-6
        exact = rationalize_matrix(pencil.value, max_denominator=64)
        assert exact == centre + direction*step
        terms = exact_sos_from_gram(exact, basis)
        # A positive rational p/q is a sum of rational squares k^2/q^2 with sum k^2=pq.
        squares = [k*form/weight.q for weight, form in terms
                   for k in sum_of_four_squares(int(weight.p*weight.q)) if k]
        q = quadratic.subs(dict(zip(parameters, (2, 2, 2, direction, direction, direction))))
        assert sp.expand(sum(h**2 for h in squares) - q*robinson) == 0
        print(f"SDP endpoint {t.value:.8f}; exact t={direction}, Gram rank {exact.rank()}, "
              f"{len(squares)} rational polynomial squares checked.")

    # A positive definite multiplier outside the cone: q=x^2+y^2+z^2+3(x+y+z)^2.
    outside = gram.subs(dict(zip(parameters, (4, 4, 4, 3, 3, 3))))
    vector = sp.Matrix([1, -1, 0, 1, 0])
    assert vector.dot(outside*vector) == -6
    print("Positive definite exterior example: v^T G v = -6.")


if __name__ == "__main__":
    quartic_basis, gram_matrix = reconstruct_gram()
    check_lattice(gram_matrix)
    check_boundary(quartic_basis, gram_matrix)
