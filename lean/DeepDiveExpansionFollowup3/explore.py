"""Exact rational SOS lengths for quadratic multiples of the fixed Robinson sextic.

Run with uv run python lean/DeepDiveExpansion/explore.py --followup3.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

import sympy as sp
from sympy.solvers.diophantine.diophantine import sum_of_four_squares, sum_of_three_squares
import z3


def heron(a, b, c):
    return (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)


def gram_entries(matrix):
    return [matrix[0, 0], matrix[1, 1], matrix[2, 2],
            matrix[1, 2], matrix[2, 0], matrix[0, 1]]


def tracefree(u, v, w, s, t):
    return sp.Matrix([[t, u, -v], [u, w - t, s], [-v, s, -w]])


def tracefree_coordinates(y):
    return sp.Matrix([y[0, 1], -y[0, 2], -y[2, 2], y[1, 2], y[0, 0]])


def check_reflections(gram, parameters, multiplier):
    # A reflection in the normal (1,r,s) is H/N. Both sides of the cleared
    # Gram identity have degree at most eight in each of r,s. The 9x9 grid
    # therefore tests a polynomial identity, including at arbitrary rationals.
    directions = [multiplier.diff(x) for x in parameters]
    pencils = [gram.diff(x) for x in parameters]
    coordinate_basis = [tracefree(*column) for column in sp.eye(5).columnspace()]
    for r, s in product(range(9), repeat=2):
        normal = sp.Matrix([1, r, s])
        norm = normal.dot(normal)
        h = norm * sp.eye(3) - 2 * normal * normal.T
        pullback = sp.Matrix.hstack(*[
            tracefree_coordinates(h * y * h.T) for y in coordinate_basis
        ])
        for q, g in zip(directions, pencils, strict=True):
            coeffs = gram_entries(h.T * q * h)
            transformed = sum((c * p for c, p in zip(coeffs, pencils, strict=True)), sp.zeros(5))
            assert pullback.T * g * pullback == norm**2 * transformed
    print("Reflection congruence: 81 interpolation nodes x 6 independent multiplier entries.")


def triangle_change(a, b, c):
    # Coordinates of the four Euclidean summands and the remaining Heron term.
    return sp.Matrix([
        [c, 0, 0, 0, 0],
        [0, b, 0, 0, 0],
        [0, 0, 0, a, 0],
        [0, 0, a, 0, (b**2 - a**2 - c**2) / (2 * a)],
        [0, 0, 0, 0, 1 / (2 * a)],
    ])


def quaternion(a, b, c, d):
    return sp.Matrix([[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]])


def check_diagonal(gram, parameters):
    a, b, c, scale = sp.symbols("a b c scale", nonzero=True)
    change = triangle_change(a, b, c)
    original = gram.subs(dict(zip(parameters, [scale*a*a, scale*b*b, scale*c*c, 0, 0, 0], strict=True)))
    normal = scale * sp.diag(1, 1, 1, 1, heron(a, b, c))
    assert (original - change.T * normal * change).applyfunc(sp.factor) == sp.zeros(5)
    assert sp.factor(4 * change.det()**2 - (a*b*c)**2) == 0
    v = sp.symbols("v0:4")
    q = quaternion(*v)
    assert (q.T * q).applyfunc(sp.expand) == sum(x*x for x in v) * sp.eye(4)
    print("Symbolic congruence to scale * <1,1,1,1,H>, nonzero change determinant,"
          " and rational four-square composition verified.")


def scalar_witness(value):
    """Shortest rational square decomposition, using the scalar two/three/four-square theorems."""
    value = sp.Rational(value)
    if value < 0:
        return None
    if not value:
        return []
    # value and its numerator times its denominator differ by a rational square.
    n = int(value.p * value.q)
    root = isqrt(n)
    if root * root == n:
        terms = [root]
    elif all(p % 4 != 3 or e % 2 == 0 for p, e in sp.factorint(n).items()):
        terms = next([x, isqrt(n - x*x)] for x in range(root + 1)
                     if isqrt(n - x*x)**2 == n - x*x)
    else:
        reduced = n
        while reduced % 4 == 0:
            reduced //= 4
        terms = sum_of_four_squares(n) if reduced % 8 == 7 else sum_of_three_squares(n)
    witness = [sp.Rational(x, value.q) for x in terms]
    assert all(witness) and sum(x*x for x in witness) == value
    return witness


def check_cancellation(certificate, change, scale_frame, scalar):
    # Pad and mix the actual polynomial certificate, then recover the scalar
    # witness from its coefficients by rational reflections in the summand space.
    padded = certificate.col_join(sp.zeros(1, 5))
    k = padded.rows
    normal = sp.Matrix(range(1, k + 1))
    mix = sp.eye(k) - 2 * normal * normal.T / normal.dot(normal)
    columns = mix * padded * change.inv() * sp.diag(scale_frame.inv(), 1)
    assert columns.T * columns == sp.diag(1, 1, 1, 1, scalar)
    for i in range(4):
        diff = columns[:, i] - sp.eye(k)[:, i]
        if diff.dot(diff):
            columns -= 2 * diff * (diff.T * columns) / diff.dot(diff)
    assert columns[:, :4] == sp.eye(k)[:, :4] and columns[:4, 4] == sp.zeros(4, 1)
    assert columns[4:, 4].dot(columns[4:, 4]) == scalar


def check_certificates(basis, source):
    # Check actual octic coefficients, independently of the Gram congruence test.
    cases = [(1, (1, 1, 2)), (1, (3, 4, 5)), (1, (1, 1, 1)), (1, (1, 2, 2))]
    cases += [(sp.Rational(n, 3), (1, 1, 1)) for n in (1, 2, 3, 7)]
    cases.append((sp.Rational(5, 7), (sp.Rational(1, 2), sp.Rational(3, 4), 1)))
    x, y, z = source["variables"]
    lengths = set()
    for scale, sides in cases:
        a, b, c = map(sp.Rational, sides)
        tail = scalar_witness(scale * heron(a, b, c))
        unit = scalar_witness(scale)
        frame = sp.zeros(4 + len(tail), 5)
        frame[:4, :4] = quaternion(*(unit + [0] * (4 - len(unit))))
        for index, entry in enumerate(tail, 4):
            frame[index, 4] = entry
        change = triangle_change(a, b, c)
        certificate = frame * change
        forms = certificate * basis
        octic = scale * ((a*x)**2 + (b*y)**2 + (c*z)**2) * source["robinson"]
        assert sp.expand(sum(f**2 for f in forms) - octic) == 0
        check_cancellation(certificate, change, frame[:4, :4], scale * heron(a, b, c))
        if scale == 1 and sides == (1, 2, 2):
            rotation = sp.Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]]) / 5
            action = sp.Matrix.hstack(*[tracefree_coordinates(rotation * tracefree(*column) * rotation.T)
                                        for column in sp.eye(5).columnspace()])
            rotated_forms = certificate * action * basis
            rotated_q = rotation.T * sp.diag(a*a, b*b, c*c) * rotation
            variables = sp.Matrix([x, y, z])
            rotated_octic = variables.dot(rotated_q * variables) * source["robinson"]
            assert rotated_q[0, 1] == sp.Rational(36, 25)
            assert sp.expand(sum(f**2 for f in rotated_forms) - rotated_octic) == 0
        lengths.add(len(forms))
    assert lengths == {4, 5, 6, 7, 8}
    print(f"Re-expanded {len(cases)} rational polynomial certificates covering lengths {sorted(lengths)}.")
    print("Recovered scalar witnesses from all nine mixed, padded certificates and checked a rotated octic.")


def check_three_square_obstruction():
    # A primitive cleared-denominator solution for M = 7 mod 8 would have at
    # least one odd entry. The bit-vector equation is reduction modulo eight.
    x, y, z, d = z3.BitVecs("x y z d", 3)
    solver = z3.Solver()
    solver.add(x*x + y*y + z*z == 7*d*d)
    solver.add(z3.Or(*[(v & 1) == 1 for v in (x, y, z, d)]))
    assert solver.check() == z3.unsat
    n = sp.symbols("n")
    assert sp.expand(heron(1, 2*n, 2*n)) == 16*n**2 - 1
    print("Z3: no primitive numerator/denominator residues represent 7 mod 8 by three rational squares.")


def fingerprints(limit=9):
    counts = []
    totals = Counter()
    isosceles = []
    for height in range(1, limit + 1):
        for a, b in combinations_with_replacement(range(1, height + 1), 2):
            if gcd(a, b, height) == 1 and a + b > height:
                totals[4 + len(scalar_witness(heron(a, b, height)))] += 1
        counts.append(totals[8])
        isosceles.append(4 + len(scalar_witness(heron(1, height, height))))
    print(f"Primitive strict triangle totals by minimum length through side {limit}: {dict(sorted(totals.items()))}")
    for title, values in [("Primitive triangles of length eight", counts), ("Lengths for (1,n,n)", isosceles)]:
        print(title, values, "minus one", [v - 1 for v in values],
              "differences", [b - a for a, b in zip(values, values[1:])])


if __name__ == "__main__":
    previous = Path(__file__).resolve().parents[1] / "PureMathNicheDiscovery" / "explore.py"
    source = run_path(str(previous))
    basis, gram = source["reconstruct_gram"]()
    check_reflections(gram, source["parameters"], source["coefficient_matrix"])
    check_diagonal(gram, source["parameters"])
    check_certificates(basis, source)
    check_three_square_obstruction()
    fingerprints()
