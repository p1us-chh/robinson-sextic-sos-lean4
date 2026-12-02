module

public import DeepDiveExpansionFollowup3.Defs

@[expose] public section

namespace DeepDiveExpansionFollowup3

open PureMathNicheDiscovery

/-- Rational orthogonal conjugation of the multiplier preserves every square budget for
the fixed sextic. On the scaled square-diagonal family, removing four rational squares
reduces the entire budget test to one scalar. Positive even isosceles sides attain eight. -/
def DeepDiveExpansionFollowup3Target : Prop :=
  (∀ (q : QuadraticMultiplier) (U : Matrix3), U.transpose * U = 1 → ∀ k : ℕ,
    SumOfSquaresWithin k (octic (conjugate q U)) ↔ SumOfSquaresWithin k (octic q)) ∧
  (∀ (scale a b c : ℚ), 0 < scale → 0 < a → 0 < b → 0 < c → ∀ k : ℕ,
    SumOfSquaresWithin k (octic (diagonalMultiplier scale a b c)) ↔
      4 ≤ k ∧ SumOfSquaresWithin (k - 4) (scale * heron a b c)) ∧
  (∀ n : ℕ, 0 < n → Even n →
    IsLeast {k : ℕ | SumOfSquaresWithin k (octic (diagonalMultiplier 1 1 n n))} 8)

end DeepDiveExpansionFollowup3
