module

import DeepDiveExpansionFollowup3.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

namespace DeepDiveExpansionFollowup3.Sanity

open MvPolynomial PureMathNicheDiscovery

noncomputable section

private abbrev x : TernaryPolynomial := X 0
private abbrev y : TernaryPolynomial := X 1
private abbrev z : TernaryPolynomial := X 2

private abbrev u := -x * y * (x ^ 2 - y ^ 2)
private abbrev v := -x * z * (x ^ 2 - z ^ 2)
private abbrev w := (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - z ^ 2)
private abbrev s := -y * z * (y ^ 2 - z ^ 2)
private abbrev t := (y ^ 2 - z ^ 2) * (x ^ 2 - y ^ 2 - z ^ 2)

-- The boundary has a four-quartic certificate, including equality in the triangle inequality.
example : SumOfSquaresWithin 4 (octic (diagonalMultiplier 1 1 1 2)) := by
  refine ⟨![2 * u, v, s, w - 2 * t], ?_⟩
  norm_num [octic, diagonalMultiplier, QuadraticMultiplier.polynomial, robinson,
    Fin.sum_univ_succ, u, v, w, s, t, x, y, z, _root_.map_ofNat]
  ring

-- This interior example uses 4 times the primitive multiplier, a rational square scaling.
example : SumOfSquaresWithin 8 (octic (diagonalMultiplier 4 1 2 2)) := by
  refine ⟨![4 * u, 4 * v, 2 * s, 2 * w - t, 3 * t, 2 * t, t, t], ?_⟩
  norm_num [octic, diagonalMultiplier, QuadraticMultiplier.polynomial, robinson,
    Fin.sum_univ_succ, u, v, w, s, t, x, y, z, _root_.map_ofNat]
  ring

example : heron 1 1 2 = 0 ∧ heron 1 2 2 = 15 ∧ heron 3 4 5 = 24 ^ 2 ∧ heron 1 1 3 < 0 := by
  norm_num [heron]

example : ¬ SumOfSquaresWithin 0 (octic (diagonalMultiplier 1 1 2 2)) := by
  rintro ⟨f, hf⟩
  have h := congrArg (eval (![1, 0, 0] : Fin 3 → ℚ)) hf
  norm_num [octic, diagonalMultiplier, QuadraticMultiplier.polynomial, robinson,
    Matrix.cons_val_succ] at h

private def rotation : Matrix3 := !![3/5, -(4/5), 0; 4/5, 3/5, 0; 0, 0, 1]

-- Rotating the multiplier alone introduces a nonzero xy coefficient.
example : rotation.transpose * rotation = 1 ∧
    (conjugate (diagonalMultiplier 1 1 2 2) rotation).xy = 36 / 25 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · norm_num [conjugate, multiplierMatrix, diagonalMultiplier, rotation, Matrix.mul_apply,
      Fin.sum_univ_succ]

end

end DeepDiveExpansionFollowup3.Sanity
