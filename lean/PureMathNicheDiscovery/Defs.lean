module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.SumsOfSquares

@[expose] public section

namespace PureMathNicheDiscovery

abbrev TernaryPolynomial := MvPolynomial (Fin 3) ℚ

open MvPolynomial

/-- The six independent entries of a symmetric rational matrix in coordinates x, y, z. -/
structure QuadraticMultiplier where
  xx : ℚ
  yy : ℚ
  zz : ℚ
  yz : ℚ
  zx : ℚ
  xy : ℚ

/-- The polynomial vᵀQv. Each mixed coefficient is twice its matrix entry. -/
noncomputable def QuadraticMultiplier.polynomial (q : QuadraticMultiplier) : TernaryPolynomial :=
  let x : TernaryPolynomial := X 0
  let y : TernaryPolynomial := X 1
  let z : TernaryPolynomial := X 2
  C q.xx * x ^ 2 + C q.yy * y ^ 2 + C q.zz * z ^ 2 +
    2 * (C q.yz * y * z + C q.zx * z * x + C q.xy * x * y)

def QuadraticMultiplier.trace (q : QuadraticMultiplier) : ℚ :=
  q.xx + q.yy + q.zz

/-- The trace of the matrix product Q · Q. -/
def QuadraticMultiplier.traceOfSquare (q : QuadraticMultiplier) : ℚ :=
  q.xx ^ 2 + q.yy ^ 2 + q.zz ^ 2 + 2 * (q.yz ^ 2 + q.zx ^ 2 + q.xy ^ 2)

/-- The homogeneous Robinson sextic, or Schur's cubic evaluated at x², y², z². -/
noncomputable def robinson : TernaryPolynomial :=
  let x : TernaryPolynomial := X 0
  let y : TernaryPolynomial := X 1
  let z : TernaryPolynomial := X 2
  x ^ 6 + y ^ 6 + z ^ 6 -
    (x ^ 4 * (y ^ 2 + z ^ 2) + y ^ 4 * (z ^ 2 + x ^ 2) + z ^ 4 * (x ^ 2 + y ^ 2)) +
    3 * x ^ 2 * y ^ 2 * z ^ 2

end PureMathNicheDiscovery
