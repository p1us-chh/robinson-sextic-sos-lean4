"""Rational LP / SDP / Sum-of-Squares (SOS) certificate helper for Lean 4 proofs.

Usage via uv:
    uv run python scripts/sos_toolkit.py --demo
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from typing import Sequence

import cvxpy as cp
import numpy as np
import sympy as sp


def rationalize_matrix(mat: np.ndarray, max_denominator: int = 10000) -> sp.Matrix:
    """Convert a floating-point symmetric matrix into an exact symmetric SymPy rational matrix."""
    sym = 0.5 * (mat + mat.T)
    rows, cols = sym.shape
    entries = []
    for i in range(rows):
        row = []
        for j in range(cols):
            val = float(sym[i, j])
            if abs(val) < 1e-10:
                row.append(sp.Integer(0))
            else:
                frac = Fraction(val).limit_denominator(max_denominator)
                row.append(sp.Rational(frac.numerator, frac.denominator))
        entries.append(row)
    return sp.Matrix(entries)


def exact_sos_from_gram(
    gram_q: sp.Matrix, monomials: Sequence[sp.Expr]
) -> list[tuple[sp.Rational, sp.Expr]]:
    """Compute exact rational PSD square-completion terms [(d_k, linear_form_k)] such that:
    m^T * gram_q * m == sum_k d_k * (linear_form_k)^2, handling rank-deficient PSD matrices.
    """
    n = gram_q.rows
    R = sp.MutableDenseMatrix(gram_q)
    if R != R.T:
        raise ValueError("Gram matrix must be symmetric")

    m_vec = list(monomials)
    terms: list[tuple[sp.Rational, sp.Expr]] = []

    while True:
        # Find largest positive diagonal pivot
        pivot_idx = -1
        best_val = sp.Rational(0)
        for i in range(n):
            diag_i = sp.nsimplify(R[i, i])
            if diag_i < 0:
                raise ValueError(f"Gram matrix is not PSD over Q: R[{i},{i}] = {diag_i} < 0")
            if diag_i > best_val:
                best_val = diag_i
                pivot_idx = i

        if pivot_idx == -1:
            # All remaining diagonal entries are 0; for PSD, entire residual matrix must be 0
            for i in range(n):
                for j in range(n):
                    if sp.nsimplify(R[i, j]) != 0:
                        raise ValueError(f"Residual has zero diagonal but nonzero off-diagonal R[{i},{j}]={R[i,j]}")
            break

        p = pivot_idx
        dp = sp.nsimplify(R[p, p])
        # Linear form: m_p + sum_{j != p} (R[p, j] / dp) * m_j
        form = sum((sp.nsimplify(R[p, j]) / dp) * m_vec[j] for j in range(n))
        terms.append((dp, sp.expand(form)))

        # Rank-1 Schur complement update: R <- R - (1 / dp) * col_p * row_p
        col_p = [sp.nsimplify(R[i, p]) for i in range(n)]
        for i in range(n):
            for j in range(n):
                R[i, j] = sp.nsimplify(R[i, j] - (col_p[i] * col_p[j]) / dp)

    return terms


def format_lean_sos_comment(terms: Sequence[tuple[sp.Rational, sp.Expr]]) -> str:
    """Format rational SOS decomposition into readable algebraic terms for Lean `ring`/`positivity`."""
    parts = [f"({coeff}) * ({expr}) ^ 2" for coeff, expr in terms]
    return " +\n  ".join(parts) if parts else "0"


def demo_sos() -> None:
    """Demo: Find an exact rational SOS proof that x^4 + y^4 - x^2*y^2 >= 0."""
    x, y = sp.symbols("x y")
    poly = x**4 + y**4 - x**2 * y**2
    monomials = [x**2, y**2, x * y]

    # Solve numeric SDP: poly == m^T Q m, Q >> 0
    Q = cp.Variable((3, 3), PSD=True)
    constraints = [
        Q[0, 0] == 1,                 # x^4
        Q[1, 1] == 1,                 # y^4
        2 * Q[0, 1] + Q[2, 2] == -1,  # x^2 y^2
        Q[0, 2] == 0,                 # x^3 y
        Q[1, 2] == 0,                 # x y^3
    ]
    prob = cp.Problem(cp.Minimize(cp.trace(Q)), constraints)
    prob.solve(solver=cp.CLARABEL)
    if Q.value is None:
        raise RuntimeError("SDP solver failed")

    Q_rat = rationalize_matrix(Q.value, max_denominator=100)
    terms = exact_sos_from_gram(Q_rat, monomials)
    reconstructed = sp.expand(sum(c * f**2 for c, f in terms))
    assert sp.expand(poly - reconstructed) == 0, f"Mismatch: {reconstructed}"
    print("[OK] Exact rational SOS decomposition verified symbolically:")
    print(f"  {poly} =")
    print("  " + format_lean_sos_comment(terms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--demo", action="store_true", help="Run rational SOS demo")
    args = parser.parse_args()
    if args.demo:
        demo_sos()
