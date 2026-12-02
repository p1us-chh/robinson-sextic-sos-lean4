module

import PureMathNicheDiscovery.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace PureMathNicheDiscovery.Sanity

noncomputable section

open MvPolynomial

private abbrev x : TernaryPolynomial := X 0
private abbrev y : TernaryPolynomial := X 1
private abbrev z : TernaryPolynomial := X 2

example : eval ![1, 0, 0] robinson = 1 ∧ eval ![1, 1, 0] robinson = 0 ∧
    eval ![1, 1, 1] robinson = 0 := by
  norm_num [robinson, Matrix.cons_val_succ]

example : eval ![1, 2, 3] (QuadraticMultiplier.mk 1 2 3 4 5 6).polynomial = 138 := by
  norm_num [QuadraticMultiplier.polynomial, Matrix.cons_val_succ]

private def boundary : QuadraticMultiplier := ⟨2, 2, 2, 1, 1, 1⟩

example : 0 < boundary.trace ∧ 2 * boundary.traceOfSquare = boundary.trace ^ 2 := by
  norm_num [boundary, QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare]

-- Four explicit rational quartics at a positive definite multiplier on the proposed boundary.
example : IsSumSq (boundary.polynomial * robinson) := by
  let u := -x * y * (x - y) * (x + y)
  let v := -x * z * (x - z) * (x + z)
  let w := (x - y) * (x + y) * (x ^ 2 + y ^ 2 - z ^ 2)
  let s := -y * z * (y - z) * (y + z)
  let t := (y - z) * (y + z) * (x ^ 2 - y ^ 2 - z ^ 2)
  let h₁ := u + v - w + t
  let h₂ := u - s - t
  let h₃ := v + s
  have cert : boundary.polynomial * robinson =
      h₁ * h₁ + (h₂ * h₂ + (h₃ * h₃ + w * w)) := by
    norm_num [boundary, QuadraticMultiplier.polynomial, robinson, h₁, h₂, h₃, u, v, w, s, t,
      x, y, z, _root_.map_ofNat]
    ring
  rw [cert]
  exact .sq_add h₁ (.sq_add h₂ (.sq_add h₃ (.mul_self w)))

private def exterior : QuadraticMultiplier := ⟨4, 4, 4, 3, 3, 3⟩

-- This strictly positive quadratic form away from the origin lies beyond the predicted boundary.
example : exterior.polynomial = x ^ 2 + y ^ 2 + z ^ 2 + 3 * (x + y + z) ^ 2 := by
  norm_num [exterior, QuadraticMultiplier.polynomial, x, y, z, _root_.map_ofNat]
  ring

example : 0 < exterior.trace ∧ exterior.trace ^ 2 < 2 * exterior.traceOfSquare := by
  norm_num [exterior, QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare]

private theorem eval_nonneg_of_sos {p : TernaryPolynomial} (h : IsSumSq p) (atPoint : Fin 3 → ℚ) :
    0 ≤ eval atPoint p := by
  induction h with
  | zero => simp
  | sq_add g _ ih =>
    simpa only [map_add, map_mul] using add_nonneg (mul_self_nonneg (eval atPoint g)) ih

private def negativeIdentity : QuadraticMultiplier := ⟨-1, -1, -1, 0, 0, 0⟩

-- The squared inequality alone also accepts the negative identity.
example : 2 * negativeIdentity.traceOfSquare ≤ negativeIdentity.trace ^ 2 ∧
    negativeIdentity.trace < 0 ∧ ¬ IsSumSq (negativeIdentity.polynomial * robinson) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [negativeIdentity, QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare]
  · norm_num [negativeIdentity, QuadraticMultiplier.trace]
  intro h
  have hn := eval_nonneg_of_sos h ![1, 0, 0]
  norm_num [negativeIdentity, QuadraticMultiplier.polynomial, robinson, Matrix.cons_val_succ] at hn

end

end PureMathNicheDiscovery.Sanity
