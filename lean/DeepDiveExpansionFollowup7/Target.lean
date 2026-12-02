module

public import DeepDiveExpansionFollowup7.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace DeepDiveExpansionFollowup7

open PureMathNicheDiscovery DeepDiveExpansionFollowup3

/-- Transfer every rational polynomial square budget to the Robinson sextic, classify
unrestricted SOS multipliers and the three-square locus, and distinguish the exact
square lengths of the two octics with multiplier (x − y)² + 2z². -/
def DeepDiveExpansionFollowup7Target : Prop :=
  (∀ (q : QuadraticMultiplier) (n : ℕ),
    (SumOfSquaresWithin n (q.polynomial * motzkin) ↔ SumOfSquaresWithin n (octic q)) ∧
    (SumOfSquaresWithin n (q.polynomial * cyclicChoiLam) ↔
      SumOfSquaresWithin n (octic (cycleMixed q)))) ∧
  (∀ q : QuadraticMultiplier,
    (IsSumSq (q.polynomial * motzkin) ↔ inMultiplierCone q) ∧
    (IsSumSq (q.polynomial * cyclicChoiLam) ↔ inMultiplierCone q)) ∧
  (∀ q : QuadraticMultiplier,
    (SumOfSquaresWithin 3 (q.polynomial * motzkin) ↔
      ∃ i j k : ℚ, q = normalMultiplier i j k) ∧
    (SumOfSquaresWithin 3 (q.polynomial * cyclicChoiLam) ↔
      ∃ i j k : ℚ, cycleMixed q = normalMultiplier i j k)) ∧
  (∀ i j k : ℚ,
    let q := normalMultiplier i j k
    (multiplierMatrix (cycleMixed q)).det = MvPolynomial.eval ![i, j, k] cyclicChoiLam ∧
    (SumOfSquaresWithin 3 (q.polynomial * cyclicChoiLam) ↔ axisOrBodyDiagonal i j k)) ∧
  (let q := normalMultiplier 1 1 0
   IsLeast {n : ℕ | SumOfSquaresWithin n (q.polynomial * motzkin)} 3 ∧
   IsLeast {n : ℕ | SumOfSquaresWithin n (q.polynomial * cyclicChoiLam)} 4)

end DeepDiveExpansionFollowup7
