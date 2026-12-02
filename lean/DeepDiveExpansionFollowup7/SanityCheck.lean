module

import DeepDiveExpansionFollowup7.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace DeepDiveExpansionFollowup7.Sanity

open MvPolynomial PureMathNicheDiscovery DeepDiveExpansionFollowup3

noncomputable section

private abbrev x : TernaryPolynomial := X 0
private abbrev y : TernaryPolynomial := X 1
private abbrev z : TernaryPolynomial := X 2
private abbrev q := normalMultiplier 1 1 0

example : q.polynomial = (x - y) ^ 2 + 2 * z ^ 2 := by
  norm_num [q, normalMultiplier, QuadraticMultiplier.polynomial, x, y, z, _root_.map_ofNat]
  ring

-- These quartics give the two upper bounds at the very same multiplier.
example : SumOfSquaresWithin 3 (q.polynomial * motzkin) := by
  let a := x * z * (y ^ 2 - z ^ 2)
  let b := x * y * (y ^ 2 - z ^ 2)
  let c := y * z * (x ^ 2 - z ^ 2)
  let d := x ^ 2 * y ^ 2 - z ^ 4
  let e := x * y * (x ^ 2 - z ^ 2)
  refine ⟨![a + c, b - d, e - d], ?_⟩
  norm_num [a, b, c, d, e, q, normalMultiplier, QuadraticMultiplier.polynomial,
    motzkin, x, y, z, Fin.sum_univ_succ, _root_.map_ofNat]
  ring

example : SumOfSquaresWithin 4 (q.polynomial * cyclicChoiLam) := by
  let a := x * z * (y ^ 2 - z ^ 2)
  let b := z ^ 2 * (x ^ 2 - y ^ 2)
  let c := y * z * (x ^ 2 - y ^ 2)
  let d := y ^ 2 * (x ^ 2 - z ^ 2)
  let e := x * y * (x ^ 2 - z ^ 2)
  refine ⟨![a + c, a, b, d - e], ?_⟩
  norm_num [a, b, c, d, e, q, normalMultiplier, QuadraticMultiplier.polynomial,
    cyclicChoiLam, x, y, z, Fin.sum_univ_succ, _root_.map_ofNat]
  ring

-- A common three-square example on an axis.
example : SumOfSquaresWithin 3 ((normalMultiplier 1 0 0).polynomial * cyclicChoiLam) := by
  refine ⟨![x * z * (y ^ 2 - z ^ 2), y * z * (x ^ 2 - y ^ 2), y ^ 2 * (x ^ 2 - z ^ 2)], ?_⟩
  norm_num [normalMultiplier, QuadraticMultiplier.polynomial, cyclicChoiLam, x, y, z,
    Fin.sum_univ_succ, _root_.map_ofNat]
  ring

example : axisOrBodyDiagonal 0 0 (3 / 5) ∧ axisOrBodyDiagonal 1 (-1) 1 ∧
    ¬ axisOrBodyDiagonal 1 1 0 := by
  norm_num [axisOrBodyDiagonal]

example : (multiplierMatrix (cycleMixed q)).det = 1 ∧
    eval (![1, 1, 0] : Fin 3 → ℚ) cyclicChoiLam = 1 ∧
    eval (![1, -1, 1] : Fin 3 → ℚ) cyclicChoiLam = 0 := by
  norm_num [q, normalMultiplier, cycleMixed, multiplierMatrix, Matrix.det_fin_three,
    cyclicChoiLam, Matrix.cons_val_succ]

example : cycleMixed ⟨2, 3, 5, 7, 11, 13⟩ = ⟨2, 3, 5, 13, 7, 11⟩ := rfl

example : inMultiplierCone ⟨3, 3, 3, 1, 0, 0⟩ ∧ inMultiplierCone q ∧
    ¬ inMultiplierCone ⟨1, 1, 9, 0, 0, 0⟩ := by
  norm_num [inMultiplierCone, q, normalMultiplier, QuadraticMultiplier.trace,
    QuadraticMultiplier.traceOfSquare]

example : ¬ SumOfSquaresWithin 0 (q.polynomial * motzkin) := by
  rintro ⟨g, hg⟩
  have h := congrArg (eval (![0, 0, 1] : Fin 3 → ℚ)) hg
  norm_num [q, normalMultiplier, QuadraticMultiplier.polynomial, motzkin, Matrix.cons_val_succ] at h

end

end DeepDiveExpansionFollowup7.Sanity
