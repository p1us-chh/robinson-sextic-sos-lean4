module

public import PureMathNicheDiscovery.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DeepDiveExpansionFollowup3

open PureMathNicheDiscovery

/-- The actual summands lie in `R`. Zero summands allow a certificate of any larger length. -/
def SumOfSquaresWithin {R : Type*} [CommSemiring R] (k : ℕ) (p : R) : Prop :=
  ∃ f : Fin k → R, p = ∑ i, (f i) ^ 2

/-- The Robinson sextic stays fixed even when the quadratic multiplier is conjugated. -/
noncomputable def octic (q : QuadraticMultiplier) : TernaryPolynomial :=
  q.polynomial * robinson

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℚ

/-- The off-diagonal entries of the symmetric matrix are half the mixed coefficients. -/
def multiplierMatrix (q : QuadraticMultiplier) : Matrix3 :=
  !![q.xx, q.xy, q.zx; q.xy, q.yy, q.yz; q.zx, q.yz, q.zz]

/-- The multiplier with matrix Uᵀ Q U. Orthogonality is a hypothesis of the target. -/
def conjugate (q : QuadraticMultiplier) (U : Matrix3) : QuadraticMultiplier :=
  let m := U.transpose * multiplierMatrix q * U
  ⟨m 0 0, m 1 1, m 2 2, m 1 2, m 2 0, m 0 1⟩

/-- A common rational scale times three rational squares as diagonal coefficients. -/
def diagonalMultiplier (scale a b c : ℚ) : QuadraticMultiplier :=
  ⟨scale * a ^ 2, scale * b ^ 2, scale * c ^ 2, 0, 0, 0⟩

/-- Sixteen times squared area for triangle sides, defined also outside the triangle region. -/
def heron (a b c : ℚ) : ℚ :=
  (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

end DeepDiveExpansionFollowup3
