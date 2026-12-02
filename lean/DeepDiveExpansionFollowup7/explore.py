"""Exact Gram pencils, rational three-square obstructions and prior-art fingerprints."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt

import sympy as sp
import z3


x, y, z = xyz = sp.symbols("x y z")
a, b, c, d, e, f = entries = sp.symbols("a b c d e f")
Q = sp.Matrix([[a, f, e], [f, b, d], [e, d, c]])
cycle = {d: f, e: d, f: e}
quadratic = (sp.Matrix(xyz).T * Q * sp.Matrix(xyz))[0]
motzkin = x**4*y**2 + x**2*y**4 + z**6 - 3*x**2*y**2*z**2
cyclic = x**4*y**2 + y**4*z**2 + z**4*x**2 - 3*x**2*y**2*z**2
robinson = sum(t**6 for t in xyz) - sum(t**4*s**2 for t in xyz for s in xyz if t != s) + 3*x**2*y**2*z**2
trace = Q.trace()
delta = trace**2 - 2*(Q**2).trace()
h = sp.Matrix(sp.symbols("h0:5"))
u, v, w, s, t = h

# Symmetric trace-zero charts in the quartic bases computed below.
charts = {
    "Motzkin": sp.Matrix([[v, -s, w], [-s, t, u], [w, u, -v-t]]),
    "Choi-Lam": sp.Matrix([[s, -u, -w], [-u, -v, t], [-w, t, v-s]]),
    "Robinson": sp.Matrix([[t, u, -v], [u, w-t, s], [-v, s, -w]]),
}


def powers(degree):
    return [(i, j, degree-i-j) for i in range(degree+1) for j in range(degree-i+1)]


def quartic_basis(name, sextic):
    """Compute the half Newton polygon over Q and impose all indicated rational zeros."""
    exponents = powers(4)
    points = [(1, j, k) for j, k in product((-1, 1), repeat=2)]
    if name == "Robinson":
        exponents.reverse()  # Matches the chart in the earlier Robinson result.
        points += [(0, 1, i) for i in (-1, 1)] + [(1, 0, i) for i in (-1, 1)]
        points += [(1, i, 0) for i in (-1, 1)]
    else:
        support = sp.Poly(quadratic * sextic, *xyz).monoms()
        hull = sp.convex_hull(*[sp.Point(sp.Rational(i, 2), sp.Rational(j, 2)) for i, j, _ in support])
        exponents = [m for m in exponents if hull.contains(sp.Point(*m[:2])) or hull.encloses_point(sp.Point(*m[:2]))]
        if name == "Motzkin":
            by_restriction = [(i, j, k) for i, j, k in powers(4) if (i > 0 and j > 0) or k >= 3]
        else:
            by_restriction = [(i, j, k) for i, j, k in powers(4)
                              if (i > 0 or (j >= 2 and k >= 1)) and (j > 0 or (i >= 1 and k >= 2))
                              and (k > 0 or (i >= 2 and j >= 1))]
        assert len(exponents) == 9 and exponents == by_restriction
    monomials = sp.Matrix([x**i*y**j*z**k for i, j, k in exponents])
    equations = sp.Matrix.vstack(*(monomials.subs(dict(zip(xyz, pt))).T for pt in points))
    assert all(sextic.subs(dict(zip(xyz, pt))) == 0 for pt in points)
    assert equations.rank() == len(points)
    return sp.Matrix([sp.factor(col.dot(monomials)) for col in equations.nullspace()])


def gram_pencil(name, sextic):
    basis = quartic_basis(name, sextic)
    pairs = list(combinations_with_replacement(range(5), 2))
    products = [sp.Poly((1 if i == j else 2)*basis[i]*basis[j], *xyz) for i, j in pairs]
    monomials = powers(8)
    design = sp.Matrix([[p.coeff_monomial(m) for p in products] for m in monomials])
    target = sp.Poly(quadratic * sextic, *xyz)
    rhs = sp.Matrix([target.coeff_monomial(m) for m in monomials])
    values, free = design.gauss_jordan_solve(rhs)
    assert design.shape == (45, 15) and design.rank() == 15 and not free.rows
    gram = sp.zeros(5)
    for (i, j), value in zip(pairs, values):
        gram[i, j] = gram[j, i] = value
    assert sp.expand(basis.dot(gram*basis) - target.as_expr()) == 0
    matrix = Q.xreplace(cycle) if name == "Choi-Lam" else Q
    chart = charts[name]
    coords = sp.Matrix([chart[0, 0], chart[1, 1], chart[1, 2], chart[0, 2], chart[0, 1]])
    assert chart.trace() == 0 and abs(coords.jacobian(h).det()) == 1
    form = ((trace*sp.eye(3) - 2*matrix)*chart**2).trace()/2
    assert sp.expand(h.dot(gram*h) - form) == 0
    assert sp.expand(4*gram.det(method="domain-ge") - matrix.det()*delta) == 0
    print(f"{name}: all 45 coefficients match, product rank 15, invertible integral chart.")
    return gram


def boundary_checks():
    """Check cofactor identities, the rational right inverse and the equality case of AM-GM."""
    P = trace*sp.eye(3)/2 - Q
    shift = sp.Symbol("shift")
    shifted = Q + shift*sp.eye(3)
    shifted_delta = shifted.trace()**2 - 2*(shifted**2).trace()
    det_series = sp.Poly(shifted.det()*shifted_delta, shift)
    e2 = Q.adjugate().trace()
    assert sp.expand(4*e2 - trace**2 - delta) == 0
    assert sp.expand(det_series.nth(0) - Q.det()*delta) == 0
    assert sp.expand(det_series.nth(1) - e2*delta - 2*trace*Q.det()) == 0
    adj = P.adjugate()
    assert sp.expand(adj.trace() - delta/4) == 0
    assert sp.expand(P.det() - (trace*delta/8 - Q.det())) == 0
    assert sp.expand((adj**2).trace() - adj.trace()**2 + 2*P.trace()*P.det()) == 0
    normal = sp.Matrix(sp.symbols("i j k"))
    out = sp.Matrix(sp.symbols("U V W"))
    norm = normal.dot(normal)
    inner = normal.dot(out)
    projector = normal*normal.T / norm
    # Each prescribed output has a symmetric trace-zero preimage under Y -> Y normal.
    lift = (out*normal.T + normal*out.T)/norm - inner*projector/norm - inner*(sp.eye(3)-projector)/(2*norm)
    assert sp.cancel(lift.trace()) == 0 and lift == lift.T
    assert (lift*normal-out).applyfunc(sp.cancel) == sp.zeros(3, 1)
    matrix = norm*sp.eye(3) - normal*normal.T
    subs = dict(zip(entries, [matrix[0, 0], matrix[1, 1], matrix[2, 2], matrix[1, 2], matrix[0, 2], matrix[0, 1]]))
    for chart in charts.values():
        image = chart*normal
        assert sp.expand((P.xreplace(subs)*chart**2).trace() - image.dot(image)) == 0
    p, q, r = [i**2 for i in normal]
    obstruction = p**2*q + q**2*r + r**2*p - 3*p*q*r
    assert obstruction == cyclic.xreplace(dict(zip(xyz, normal)))
    assert sp.expand(Q.xreplace(cycle).det().xreplace(subs) - obstruction) == 0
    p, q, r = z3.Reals("p q r")
    gap = p*p*q + q*q*r + r*r*p - 3*p*q*r
    exceptional = z3.Or(z3.And(p == q, q == r), z3.And(p == 0, q == 0),
                        z3.And(q == 0, r == 0), z3.And(r == 0, p == 0))
    solver = z3.SolverFor("QF_NRA")
    solver.add(p >= 0, q >= 0, r >= 0, z3.Or(gap < 0, (gap == 0) != exceptional))
    assert solver.check() == z3.unsat
    print("Determinant shift, cofactors, projection squares and rational right inverse verified.")
    print("Z3: no exceptional-direction counterexample.")


def cyclic_entries(values):
    a, b, c, d, e, f = values
    return a, b, c, f, d, e


def rational_square(r):
    return r >= 0 and isqrt(r.numerator)**2 == r.numerator and isqrt(r.denominator)**2 == r.denominator


def has_square_normal(values):
    a, b, c, d, e, f = values
    diag = [(Fraction(a+b+c, 2) - i) for i in (a, b, c)]
    if not all(rational_square(i) for i in diag):
        return False
    roots = [Fraction(isqrt(i.numerator), isqrt(i.denominator)) for i in diag]
    for sign1, sign2 in product((1, -1), repeat=2):
        i, j, k = roots[0], sign1*roots[1], sign2*roots[2]
        if (-j*k, -k*i, -i*j) == (d, e, f):
            return True
    return False


def grid_check(grams):
    # Twice each pencil has integer entries. A size-three minor must be divided by 8
    # before checking the rational Gram discriminant.
    subsets = [idx for n in range(1, 6) for idx in combinations(range(5), n)]
    tests = []
    for gram in grams:
        minors = [(2*gram).extract(idx, idx).det(method="domain-ge") for idx in subsets]
        tests.append(sp.lambdify(entries, [sp.expand(m) for m in minors], "math"))
    feasible = [0, 0]
    short = [0, 0]
    for diag in product(range(4), repeat=3):
        for mixed in product(range(-2, 3), repeat=3):
            values = diag + mixed
            in_cone = sum(diag)**2 >= 2*(sum(i*i for i in diag) + 2*sum(i*i for i in mixed))
            for j, test in enumerate(tests):
                vals = test(*values)
                psd = min(vals) >= 0
                assert psd == in_cone
                feasible[j] += psd
                if not psd:
                    continue
                rank = max((len(idx) for idx, m in zip(subsets, vals) if m), default=0)
                d3 = next((m for idx, m in zip(subsets, vals) if len(idx) == 3 and m), 0)
                passes = rank == 0 or (rank == 3 and rational_square(Fraction(d3, 8)))
                assert passes == has_square_normal(cyclic_entries(values) if j else values)
                short[j] += passes
    print(f"8000 integer matrices: PSD counts {feasible}, three-square counts {short} (zero included).")


def separating_example(grams):
    values = dict(zip(entries, (1, 1, 2, 0, 0, -1)))
    certificates = ([u+w, v-s, t-s], [u+w, u, v, s-t])
    for gram, squares in zip(grams, certificates):
        concrete = gram.subs(values)
        assert sp.expand(h.dot(concrete*h) - sum(g**2 for g in squares)) == 0
        assert concrete.rank() == len(squares)
    # Twice this Motzkin multiplier has the same real rank but a nonsquare ternary discriminant.
    doubled = 2*grams[0].subs(values)
    assert doubled.rank() == 3 and doubled.extract([0, 1, 4], [0, 1, 4]).det() == 8
    print("For (x-y)^2+2z^2 the exact lengths are 3 and 4. Doubling obstructs 3 for Motzkin.")


def fingerprints(cyclic_gram, height=9):
    minors = [(2*cyclic_gram).extract(idx, idx).det(method="domain-ge")
              for idx in combinations(range(5), 4)]
    evaluate_minors = sp.lambdify(entries, minors, "math")
    counts = []
    for bound in range(1, height+1):
        count = common = 0
        for i, j, k in product(range(-bound, bound+1), repeat=3):
            if gcd(i, j, k) != 1 or next(n for n in (i, j, k) if n) < 0:
                continue
            values = (j*j+k*k, i*i+k*k, i*i+j*j, -j*k, -k*i, -i*j)
            if any(evaluate_minors(*values)):
                count += 1
            else:
                # A reconstructed rational normal supplies the three squares via the chart.
                assert has_square_normal(cyclic_entries(values))
                common += 1
        assert common == 7
        counts.append(count)
    print("Primitive normal directions of height at most H with different three-square decisions:")
    print("values", counts, "minus one", [x-1 for x in counts], "differences", [y-x for x, y in zip(counts, counts[1:])])


if __name__ == "__main__":
    grams = [gram_pencil("Motzkin", motzkin), gram_pencil("Choi-Lam", cyclic)]
    gram_pencil("Robinson", robinson)
    boundary_checks()
    grid_check(grams)
    separating_example(grams)
    fingerprints(grams[1])
