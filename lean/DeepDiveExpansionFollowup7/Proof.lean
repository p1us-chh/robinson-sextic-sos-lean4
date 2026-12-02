module

public import DeepDiveExpansionFollowup7.Target
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLin
import all DeepDiveExpansionFollowup3.Proof
import PureMathNicheDiscovery.Proof

@[expose] public section

namespace DeepDiveExpansionFollowup7

noncomputable section

open MvPolynomial PureMathNicheDiscovery DeepDiveExpansionFollowup3
open scoped BigOperators

private inductive Family
  | motzkin | cyclic

private def Family.value {R : Type*} [CommRing R] (s : Family) (x y z : R) : R :=
  match s with
  | .motzkin => x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + z ^ 6 - 3 * x ^ 2 * y ^ 2 * z ^ 2
  | .cyclic => x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 - 3 * x ^ 2 * y ^ 2 * z ^ 2

private def Family.multiplier (s : Family) (q : QuadraticMultiplier) : QuadraticMultiplier :=
  match s with
  | .motzkin => q
  | .cyclic => cycleMixed q

private def valueAt (s : Family) (q : QuadraticMultiplier) (x y z : ℚ) : ℚ :=
  (q.xx * x ^ 2 + q.yy * y ^ 2 + q.zz * z ^ 2 +
    2 * (q.yz * y * z + q.zx * z * x + q.xy * x * y)) * s.value x y z

/-- Express the quartics of both families in the Robinson trace-free coordinates. -/
private def basisAt {R : Type*} [CommRing R] (s : Family) (x y z : R) : Fin 5 → R :=
  let a := x * z * (y ^ 2 - z ^ 2)
  let e := x * y * (x ^ 2 - z ^ 2)
  match s with
  | .motzkin =>
    let b := x * y * (y ^ 2 - z ^ 2)
    ![z ^ 4 - x ^ 2 * y ^ 2, -y * z * (x ^ 2 - z ^ 2), b + e, a, b]
  | .cyclic =>
    let d := y ^ 2 * (x ^ 2 - z ^ 2)
    ![-a, y * z * (x ^ 2 - y ^ 2), d - z ^ 2 * (x ^ 2 - y ^ 2), e, d]

private theorem basis_identity (s : Family) (q : QuadraticMultiplier) (x y z : ℚ) :
    form (s.multiplier q) (basisAt s x y z) = valueAt s q x y z := by
  cases s <;> simp [form, pencil, pairing, basisAt, Family.multiplier, cycleMixed,
    valueAt, Family.value] <;> ring

private abbrev productPoly (s : Family) (q : QuadraticMultiplier) : TernaryPolynomial :=
  q.polynomial * s.value (X 0) (X 1) (X 2)

private theorem homogeneous_parts (s : Family) (q : QuadraticMultiplier) {n : ℕ}
    (h : SumOfSquaresWithin n (productPoly s q)) :
    ∃ c : Fin n → Fin 15 → ℚ, ∀ x y z,
      ∑ i, (quarticValue (c i) x y z) ^ 2 = valueAt s q x y z := by
  obtain ⟨p, hp⟩ := h
  choose c hc using fun i => quartic_part (p i)
  refine ⟨c, fun x y z => ?_⟩
  simp_rw [← hc]
  apply middle_coeff
  have hr : ray x y z (productPoly s q) =
      Polynomial.C (valueAt s q x y z) * Polynomial.X ^ 8 := by
    cases s <;> simp [ray, productPoly, QuadraticMultiplier.polynomial, valueAt,
      Family.value, _root_.map_ofNat] <;> ring
  simpa only [map_sum, map_pow, hr] using congrArg (ray x y z) hp.symm

/-- In one variable the order at zero of a sum of rational squares cannot cancel. -/
private theorem square_divisibility {n : ℕ} (m : ℕ) (p : Fin n → Polynomial ℚ)
    (g : Polynomial ℚ) (h : ∑ i, (p i) ^ 2 = Polynomial.X ^ (2 * m) * g) (i : Fin n) :
    Polynomial.X ^ m ∣ p i := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have hz : ∑ j, ((p j).coeff 0) ^ 2 = 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum] using
        congrArg (Polynomial.eval 0) h
    have hd j : Polynomial.X * (p j).divX = p j := by
      simpa [single_square_zero hz j] using Polynomial.X_mul_divX_add (p j)
    have hq : ∑ j, ((p j).divX) ^ 2 = Polynomial.X ^ (2 * m) * g := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)))
      calc
        Polynomial.X ^ 2 * (∑ j, ((p j).divX) ^ 2) = ∑ j, (Polynomial.X * (p j).divX) ^ 2 := by
          simp [Finset.mul_sum, mul_pow]
        _ = Polynomial.X ^ (2 * (m + 1)) * g := by simpa only [hd] using h
        _ = _ := by rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    obtain ⟨r, hr⟩ := ih (fun j => (p j).divX) hq
    exact ⟨r, by rw [← hd i, hr, pow_succ]; ring⟩

private theorem line_zeros {n : ℕ} (m : ℕ) (a b c d e : Fin n → ℚ) (A B D : ℚ)
    (h : ∀ t : ℚ, ∑ i, (a i + b i * t + c i * t ^ 2 + d i * t ^ 3 + e i * t ^ 4) ^ 2 =
      t ^ (2 * m) * (A + B * t + D * t ^ 2)) (i : Fin n) :
    (0 < m → a i = 0) ∧ (1 < m → b i = 0) ∧ (2 < m → c i = 0) := by
  let p (j : Fin n) := Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X ^ 1 +
    Polynomial.C (c j) * Polynomial.X ^ 2 + Polynomial.C (d j) * Polynomial.X ^ 3 +
    Polynomial.C (e j) * Polynomial.X ^ 4
  let g := Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C D * Polynomial.X ^ 2
  have hp : ∑ j, (p j) ^ 2 = Polynomial.X ^ (2 * m) * g := by
    apply Polynomial.funext
    intro t
    simpa [p, g, Polynomial.eval_finsetSum] using h t
  have hz := Polynomial.X_pow_dvd_iff.mp (square_divisibility m p g hp i)
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · have h₀ := hz 0 hh
    norm_num only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      ite_true, ite_false, zero_add, add_zero] at h₀
    exact h₀
  · have h₀ := hz 1 hh
    norm_num only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      ite_true, ite_false, zero_add, add_zero] at h₀
    exact h₀
  · have h₀ := hz 2 hh
    norm_num only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      ite_true, ite_false, zero_add, add_zero] at h₀
    exact h₀

private def basisCoeffs (s : Family) (c : Fin 15 → ℚ) : Fin 5 → ℚ :=
  match s with
  | .motzkin => ![-c 3, -c 4, c 1, c 7, c 6 - c 1]
  | .cyclic => ![-c 7, c 4, -c 5, c 1, c 3 + c 5]

private theorem quartic_in_basis (s : Family) (q : QuadraticMultiplier) {n : ℕ}
    (c : Fin n → Fin 15 → ℚ)
    (hc : ∀ x y z, ∑ i, (quarticValue (c i) x y z) ^ 2 = valueAt s q x y z)
    (i : Fin n) (x y z : ℚ) :
    quarticValue (c i) x y z = linearValue (basisCoeffs s (c i)) (basisAt s x y z) := by
  have signPoint (y z : ℚ) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) : quarticValue (c i) 1 y z = 0 := by
    apply single_square_zero (i := i)
    rw [hc]
    cases s <;> simp [valueAt, Family.value, show y ^ 4 = 1 by linear_combination (y^2+1)*hy,
      show z ^ 4 = 1 by linear_combination (z^2+1)*hz,
      show z ^ 6 = 1 by linear_combination (z^4+z^2+1)*hz, hy, hz] <;> norm_num
  have s₁ := signPoint 1 1 (by norm_num) (by norm_num)
  have s₂ := signPoint 1 (-1) (by norm_num) (by norm_num)
  have s₃ := signPoint (-1) 1 (by norm_num) (by norm_num)
  have s₄ := signPoint (-1) (-1) (by norm_num) (by norm_num)
  norm_num [quarticValue, exponents, Fin.sum_univ_succ] at s₁ s₂ s₃ s₄
  cases s with
  | motzkin =>
    have mx := line_zeros 3 (fun j => c j 0) (fun j => c j 2) (fun j => c j 5) (fun j => c j 9) (fun j => c j 14)
      q.xx (2*q.zx) q.zz (fun t => by
        calc
          _ = ∑ j, (quarticValue (c j) 1 0 t) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [quarticValue, exponents, Fin.sum_univ_succ]
            ring
          _ = _ := (hc 1 0 t).trans (by simp [valueAt, Family.value]; ring)) i
    have my := line_zeros 3 (fun j => c j 10) (fun j => c j 11) (fun j => c j 12) (fun j => c j 13) (fun j => c j 14)
      q.yy (2*q.yz) q.zz (fun t => by
        calc
          _ = ∑ j, (quarticValue (c j) 0 1 t) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [quarticValue, exponents, Fin.sum_univ_succ]
            ring
          _ = _ := (hc 0 1 t).trans (by simp [valueAt, Family.value]; ring)) i
    have z0 := mx.1 (by decide)
    have z1 := mx.2.1 (by decide)
    have z2 := mx.2.2 (by decide)
    have z3 := my.1 (by decide)
    have z4 := my.2.1 (by decide)
    have z5 := my.2.2 (by decide)
    have r8 : c i 8 = -c i 1 - c i 6 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r9 : c i 9 = -c i 7 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r13 : c i 13 = -c i 4 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r14 : c i 14 = -c i 3 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    simp [quarticValue, exponents, Fin.sum_univ_succ, linearValue, basisCoeffs, basisAt,
      z0, z1, z2, z3, z4, z5, r8, r9, r13, r14]
    ring
  | cyclic =>
    have cx := line_zeros 2 (fun j => c j 0) (fun j => c j 2) (fun j => c j 5) (fun j => c j 9) (fun j => c j 14)
      q.xx (2*q.zx) q.zz (fun t => by
        calc
          _ = ∑ j, (quarticValue (c j) 1 0 t) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [quarticValue, exponents, Fin.sum_univ_succ]
            ring
          _ = _ := (hc 1 0 t).trans (by simp [valueAt, Family.value]; ring)) i
    have cy := line_zeros 2 (fun j => c j 10) (fun j => c j 6) (fun j => c j 3) (fun j => c j 1) (fun j => c j 0)
      q.yy (2*q.xy) q.xx (fun t => by
        calc
          _ = ∑ j, (quarticValue (c j) t 1 0) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [quarticValue, exponents, Fin.sum_univ_succ]
            ring
          _ = _ := (hc t 1 0).trans (by simp [valueAt, Family.value]; ring)) i
    have cz := line_zeros 2 (fun j => c j 14) (fun j => c j 13) (fun j => c j 12) (fun j => c j 11) (fun j => c j 10)
      q.zz (2*q.yz) q.yy (fun t => by
        calc
          _ = ∑ j, (quarticValue (c j) 0 t 1) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [quarticValue, exponents, Fin.sum_univ_succ]
            ring
          _ = _ := (hc 0 t 1).trans (by simp [valueAt, Family.value]; ring)) i
    have z0 := cx.1 (by decide)
    have z1 := cx.2.1 (by decide)
    have z2 := cy.1 (by decide)
    have z3 := cy.2.1 (by decide)
    have z4 := cz.1 (by decide)
    have z5 := cz.2.1 (by decide)
    have r8 : c i 8 = -c i 1 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r9 : c i 9 = -c i 7 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r11 : c i 11 = -c i 4 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    have r12 : c i 12 = -c i 3 - c i 5 := by linarith only [s₁, s₂, s₃, s₄, z0, z1, z2, z3, z4, z5]
    simp [quarticValue, exponents, Fin.sum_univ_succ, linearValue, basisCoeffs, basisAt,
      z0, z1, z2, z3, z4, z5, r8, r9, r11, r12]
    ring

/-- Evaluations on fifteen rational rays distinguish the fifteen basis products. -/
private theorem basis_unique (s : Family) (c : Fin 15 → ℚ)
    (h : ∀ x y z, quadraticValue c (basisAt s x y z) = 0) : c = 0 := by
  cases s with
  | motzkin =>
    have h0 := h 0 0 1
    have h1 := h 0 1 (-1)
    have h2 := h 0 1 1
    have h3 := h 1 (-1) 0
    have h4 := h 1 0 (-1)
    have h5 := h 1 0 1
    have h6 := h 1 1 0
    have h7 := h 1 (-2) 0
    have h8 := h 1 2 0
    have h9 := h 2 (-1) 0
    have h10 := h 1 (-2) (-1)
    have h11 := h 1 (-1) (-2)
    have h12 := h 1 (-1) 2
    have h13 := h 1 1 (-2)
    have h14 := h 2 (-1) (-1)
    norm_num [quadraticValue, dotProduct, products, basisAt, Fin.sum_univ_succ]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    funext j
    fin_cases j <;> norm_num <;>
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  | cyclic =>
    have h0 := h 0 1 (-1)
    have h1 := h 0 1 1
    have h2 := h 1 (-1) 0
    have h3 := h 1 0 (-1)
    have h4 := h 1 0 1
    have h5 := h 1 1 0
    have h6 := h 0 1 (-2)
    have h7 := h 1 (-2) 0
    have h8 := h 1 0 (-2)
    have h9 := h 1 (-2) (-1)
    have h10 := h 1 (-2) 1
    have h11 := h 1 (-1) (-2)
    have h12 := h 1 1 (-2)
    have h13 := h 2 (-1) (-1)
    have h14 := h 2 (-1) 1
    norm_num [quadraticValue, dotProduct, products, basisAt, Fin.sum_univ_succ]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    funext j
    fin_cases j <;> norm_num <;>
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem budget_factor (s : Family) (q : QuadraticMultiplier) (n : ℕ) :
    SumOfSquaresWithin n (productPoly s q) ↔ Factors n (form (s.multiplier q)) := by
  classical
  let A := s.multiplier q
  constructor
  · intro h
    obtain ⟨c, hc⟩ := homogeneous_parts s q h
    let B : Matrix (Fin n) (Fin 5) ℚ := fun i => basisCoeffs s (c i)
    let S (j : Fin 15) := ∑ i, squareCoeffs (B i) j
    let G := pencilCoeffs A.xx A.yy A.zz A.yz A.zx A.xy
    have hS (v : V 5) : quadraticValue S v = ∑ i, (linearValue (B i) v) ^ 2 := by
      simp only [← square_expansion, quadraticValue, dotProduct, S, Finset.sum_mul]
      rw [Finset.sum_comm]
    have eqSG : S - G = 0 := by
      apply basis_unique s
      intro x y z
      rw [quadraticValue, sub_dotProduct]
      change quadraticValue S _ - quadraticValue G _ = 0
      rw [hS, pencil_expansion]
      change _ - form (s.multiplier q) _ = 0
      rw [basis_identity, ← hc]
      simp_rw [quartic_in_basis s q c hc]
      exact sub_self _
    refine ⟨B.mulVecLin, fun v => ?_⟩
    have hrow (i) : B.mulVecLin v i = linearValue (B i) v := by
      change dotProduct (B i) v = _
      simp [dotProduct, Fin.sum_univ_succ, linearValue]
      ring
    change _ = pencil A.xx A.yy A.zz A.yz A.zx A.xy v
    rw [← pencil_expansion]
    change _ = quadraticValue G v
    rw [← sub_eq_zero.mp eqSG, hS]
    simp [dotProduct, hrow, sq]
  · rintro ⟨L, hL⟩
    let p := basisAt s (X 0 : TernaryPolynomial) (X 1) (X 2)
    let f (i : Fin n) : TernaryPolynomial := ∑ j, C (L (Pi.single j 1) i) * p j
    refine ⟨f, ?_⟩
    apply MvPolynomial.funext
    intro x
    let v := basisAt s (x 0) (x 1) (x 2)
    have hp (j) : eval x (p j) = v j := by
      cases s <;> fin_cases j <;> simp [p, v, basisAt]
    have hf (i) : eval x (f i) = L v i := by
      have hh := congrFun (congrArg L (pi_eq_sum_univ' v)) i
      simpa [f, map_sum, hp, Finset.sum_apply, mul_comm] using hh.symm
    rw [map_sum]
    simp only [sq, map_mul, hf]
    change _ = dotProduct (L v) (L v)
    rw [hL, basis_identity]
    cases s <;> simp [QuadraticMultiplier.polynomial, Family.value, valueAt]

private theorem transfer (s : Family) (q : QuadraticMultiplier) (n : ℕ) :
    SumOfSquaresWithin n (productPoly s q) ↔ SumOfSquaresWithin n (octic (s.multiplier q)) :=
  (budget_factor s q n).trans (budget_iff_factor _ _).symm

private theorem finite_budget {p : TernaryPolynomial} :
    IsSumSq p ↔ ∃ n, SumOfSquaresWithin n p := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨n, f, hf⟩ := ih
      exact ⟨n + 1, Fin.cons a f, by simp [Fin.sum_univ_succ, ← pow_two, hf]⟩
  · rintro ⟨n, f, rfl⟩
    exact IsSumSq.sum_sq _ _

private theorem cone_transfer (s : Family) (q : QuadraticMultiplier) :
    IsSumSq (productPoly s q) ↔ inMultiplierCone q := by
  calc
    _ ↔ IsSumSq (octic (s.multiplier q)) := by
      rw [finite_budget, finite_budget]
      exact exists_congr (transfer s q)
    _ ↔ inMultiplierCone (s.multiplier q) := PureMathNicheDiscovery.solution _
    _ ↔ _ := by
      cases s with
      | motzkin => rfl
      | cyclic =>
        simp only [inMultiplierCone, Family.multiplier, cycleMixed, QuadraticMultiplier.trace,
          QuadraticMultiplier.traceOfSquare]
        ring_nf

/-- The Gram matrix of the Robinson pencil in its five quartic coordinates. -/
private def gramMatrix (q : QuadraticMultiplier) : Matrix (Fin 5) (Fin 5) ℚ :=
  let h := (-q.xx + q.yy - q.zz) / 2
  !![q.zz, q.yz, -q.xy, -q.zx, 0;
     q.yz, q.yy, -q.zx, q.xy, q.zx;
     -q.xy, -q.zx, q.xx, 0, h;
     -q.zx, q.xy, 0, q.xx, q.yz;
     0, q.zx, h, q.yz, q.zz]

private theorem factor_matrix {n : ℕ} {q : QuadraticMultiplier} (h : Factors n (form q)) :
    ∃ B : Matrix (Fin n) (Fin 5) ℚ, B.transpose * B = gramMatrix q := by
  obtain ⟨L, hL⟩ := h
  let B : Matrix (Fin n) (Fin 5) ℚ := fun i j => L (Pi.single j 1) i
  have polar (u v : V 5) : dotProduct (L u) (L v) = (form q (u + v) - form q u - form q v) / 2 := by
    rw [← hL, map_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (L v) (L u), hL, hL]
    ring
  refine ⟨B, ?_⟩
  ext i j
  change dotProduct (L (Pi.single i 1)) (L (Pi.single j 1)) = _
  rw [polar]
  fin_cases i <;> fin_cases j <;>
    norm_num [form, pencil, pairing, Pi.single_apply, gramMatrix] <;> ring

private theorem rank_bound {n : ℕ} {q : QuadraticMultiplier} (h : Factors n (form q)) :
    (gramMatrix q).rank ≤ n := by
  obtain ⟨B, hB⟩ := factor_matrix h
  rw [← hB]
  exact (Matrix.rank_mul_le_right _ _).trans (by simpa using B.rank_le_card_height)

private def delta (q : QuadraticMultiplier) := q.trace ^ 2 - 2 * q.traceOfSquare

private def second (q : QuadraticMultiplier) :=
  q.xx * q.yy + q.yy * q.zz + q.zz * q.xx - q.yz ^ 2 - q.zx ^ 2 - q.xy ^ 2

private def determinant (q : QuadraticMultiplier) :=
  q.xx * q.yy * q.zz + 2 * q.yz * q.zx * q.xy - q.xx * q.yz ^ 2 -
    q.yy * q.zx ^ 2 - q.zz * q.xy ^ 2

private def minor4 (q : QuadraticMultiplier) (i j : Fin 5) :=
  ((gramMatrix q).submatrix i.succAbove j.succAbove).det

set_option maxHeartbeats 2400000 in
private theorem gram_constant (q : QuadraticMultiplier) :
    4 * (gramMatrix q).det = delta q * determinant q := by
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply]
  norm_num [gramMatrix, Fin.succAbove, delta, determinant,
    QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare]
  ring

set_option maxHeartbeats 2400000 in
/-- The coefficient of the linear term when the multiplier moves in the identity direction. -/
private theorem gram_linear (q : QuadraticMultiplier) :
    4 * (minor4 q 0 0 + minor4 q 1 1 + minor4 q 2 2 + minor4 q 3 3 +
      minor4 q 4 4 - minor4 q 2 4) =
      delta q * second q + 2 * q.trace * determinant q := by
  simp only [minor4, Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Fin.sum_univ_succ, Matrix.submatrix_apply]
  norm_num [gramMatrix, Fin.succAbove, delta, second, determinant,
    QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare]
  ring

private theorem zero_det_of_rank_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (h : A.rank < n) :
    A.det = 0 := by
  by_contra hn
  simp [Matrix.rank_of_det_ne_zero hn] at h

/-- A rank-three factor annihilates the determinant and all four-row minors. -/
private theorem boundary {q : QuadraticMultiplier} (hf : Factors 3 (form q)) :
    delta q = 0 ∧ determinant q = 0 := by
  have hr := rank_bound hf
  have hm (i j : Fin 5) : minor4 q i j = 0 :=
    zero_det_of_rank_lt (lt_of_le_of_lt (((gramMatrix q).rank_submatrix_le i.succAbove j.succAbove).trans hr)
      (by decide : 3 < 4))
  have h₀ := gram_constant q
  have h₁ := gram_linear q
  rw [zero_det_of_rank_lt (lt_of_le_of_lt hr (by decide : 3 < 5)), mul_zero] at h₀
  simp only [hm, add_zero, sub_zero, mul_zero] at h₁
  have hcone : inMultiplierCone q := (PureMathNicheDiscovery.solution q).mp
    (finite_budget.mpr ⟨3, (budget_iff_factor q 3).mpr hf⟩)
  have hd : 0 ≤ delta q := sub_nonneg.mpr hcone.2
  have he : 4 * second q = delta q + q.trace ^ 2 := by
    unfold second delta QuadraticMultiplier.trace QuadraticMultiplier.traceOfSquare
    ring
  have hD : delta q = 0 := by
    by_contra hn
    have hk : determinant q = 0 := (mul_eq_zero.mp h₀.symm).resolve_left hn
    rw [hk, mul_zero, add_zero] at h₁
    have hs := (mul_eq_zero.mp h₁.symm).resolve_left hn
    nlinarith only [he, hs, lt_of_le_of_ne hd (Ne.symm hn), sq_nonneg q.trace]
  refine ⟨hD, ?_⟩
  rw [hD, zero_mul, zero_add] at h₁
  by_cases ht : q.trace = 0
  · have hn := hcone.2
    rw [ht] at hn
    simp only [QuadraticMultiplier.traceOfSquare] at hn
    have hz : q.xx = 0 ∧ q.yy = 0 ∧ q.zz = 0 ∧ q.yz = 0 ∧ q.zx = 0 ∧ q.xy = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg q.xx, sq_nonneg q.yy, sq_nonneg q.zz, sq_nonneg q.yz,
          sq_nonneg q.zx, sq_nonneg q.xy]
    obtain ⟨ha, hb, hc, hd', he', hf'⟩ := hz
    simp [determinant, ha, hb, hc, hd', he', hf']
  · exact (mul_eq_zero.mp h₁.symm).resolve_left (mul_ne_zero (by norm_num) ht)

/-- If P has entries (a,b,c,d,e,f), this is (tr P)I − P. -/
private def fromCenter (a b c d e f : ℚ) : QuadraticMultiplier :=
  ⟨b + c, a + c, a + b, -d, -e, -f⟩

private def scaledNormal (l i j k : ℚ) : QuadraticMultiplier :=
  fromCenter (l * i ^ 2) (l * j ^ 2) (l * k ^ 2) (l * j * k) (l * k * i) (l * i * j)

private theorem center_representation (q : QuadraticMultiplier) :
    q = fromCenter (q.trace / 2 - q.xx) (q.trace / 2 - q.yy) (q.trace / 2 - q.zz)
      (-q.yz) (-q.zx) (-q.xy) := by
  cases q
  unfold fromCenter QuadraticMultiplier.trace
  congr 1 <;> simp <;> ring

private theorem cofactor_zeros (a b c d e f : ℚ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + 2 * (d ^ 2 + e ^ 2 + f ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hz : a ^ 2 = 0 ∧ b ^ 2 = 0 ∧ c ^ 2 = 0 ∧ d ^ 2 = 0 ∧ e ^ 2 = 0 ∧ f ^ 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c,
      sq_nonneg d, sq_nonneg e, sq_nonneg f]
  simpa using hz

/-- Vanishing of the second and third symmetric functions of P forces its adjugate to vanish. -/
private theorem centered_normal (a b c d e f : ℚ) (hD : delta (fromCenter a b c d e f) = 0)
    (hK : determinant (fromCenter a b c d e f) = 0) :
    ∃ l i j k, fromCenter a b c d e f = scaledNormal l i j k := by
  have hs : a*b + b*c + c*a - d^2 - e^2 - f^2 = 0 := by
    dsimp [delta, fromCenter, QuadraticMultiplier.trace, QuadraticMultiplier.traceOfSquare] at hD
    linear_combination hD / 4
  have hp : a*b*c + 2*d*e*f - a*d^2 - b*e^2 - c*f^2 = 0 := by
    dsimp [determinant, fromCenter] at hK
    linear_combination (a+b+c)*hs - hK
  obtain ⟨hbc, hac, hab, had, hbe, hcf⟩ := cofactor_zeros (b*c - d^2) (a*c - e^2)
    (a*b - f^2) (a*d - e*f) (b*e - d*f) (c*f - d*e) (by
      linear_combination (a*b + b*c + c*a - d^2 - e^2 - f^2)*hs - 2*(a+b+c)*hp)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a
      subst b
      have hd : d = 0 := by simpa using hbc
      have he : e = 0 := by simpa using hac
      have hf : f = 0 := by simpa using hab
      exact ⟨c, 0, 0, 1, by simp [scaledNormal, hd, he, hf]⟩
    · refine ⟨1/b, f, b, d, ?_⟩
      unfold scaledNormal
      congr 1 <;> field_simp [hb] <;> nlinarith only [hab, hbc, hbe]
  · refine ⟨1/a, a, f, e, ?_⟩
    unfold scaledNormal
    congr 1 <;> field_simp [ha] <;> nlinarith only [hab, hac, had]

/-- This rectangular matrix applies an arbitrary trace-free symmetric matrix to (i,j,k). -/
private def normalMatrix (i j k : ℚ) : Matrix (Fin 3) (Fin 5) ℚ :=
  !![j, -k, 0, 0, i; i, 0, j, k, -j; 0, -i, -k, j, 0]

private theorem normal_form (l i j k : ℚ) (v : V 5) :
    form (scaledNormal l i j k) v =
      l * dotProduct ((normalMatrix i j k).mulVec v) ((normalMatrix i j k).mulVec v) := by
  simp [form, pencil, pairing, scaledNormal, fromCenter, normalMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

private theorem normal_gram (l i j k : ℚ) :
    gramMatrix (scaledNormal l i j k) =
      l • ((normalMatrix i j k).transpose * normalMatrix i j k) := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [gramMatrix, scaledNormal, fromCenter,
    normalMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp

private theorem normal_minor (i j k : ℚ) (hn : ¬ (i = 0 ∧ j = 0 ∧ k = 0)) :
    ∃ col : Fin 3 → Fin 5, ((normalMatrix i j k).submatrix id col).det ≠ 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have hk : k ≠ 0 := fun hk => hn ⟨hi, hj, hk⟩
      refine ⟨![1,3,2], ?_⟩
      simpa [normalMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, hi, hj] using
        (show k * (k * k) ≠ 0 from mul_ne_zero hk (mul_ne_zero hk hk))
    · refine ⟨![0,3,4], ?_⟩
      have h : ((normalMatrix i j k).submatrix id ![0,3,4]).det = j * (j^2 + i^2) := by
        simp [normalMatrix, Matrix.det_fin_three, Matrix.submatrix_apply]
        ring
      rw [h]
      exact mul_ne_zero hj (by nlinarith [sq_pos_of_ne_zero hj, sq_nonneg i])
  · refine ⟨![0,1,4], ?_⟩
    have h : ((normalMatrix i j k).submatrix id ![0,1,4]).det = -i * (i^2 + j^2) := by
      simp [normalMatrix, Matrix.det_fin_three, Matrix.submatrix_apply]
      ring
    rw [h]
    exact mul_ne_zero (neg_ne_zero.mpr hi) (by nlinarith [sq_pos_of_ne_zero hi, sq_nonneg j])

private theorem square_scale {l i j k : ℚ} (hl : l ≠ 0) (hn : ¬ (i = 0 ∧ j = 0 ∧ k = 0))
    (hf : Factors 3 (form (scaledNormal l i j k))) : ∃ r : ℚ, l = r ^ 2 := by
  obtain ⟨B, hB⟩ := factor_matrix hf
  obtain ⟨col, hcol⟩ := normal_minor i j k hn
  rw [normal_gram] at hB
  let A := (normalMatrix i j k).submatrix id col
  let D := B.submatrix id col
  have h : D.transpose * D = l • (A.transpose * A) := by
    ext u v
    exact congrFun (congrFun hB (col u)) (col v)
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin] at hd
  have hA : A.det ≠ 0 := hcol
  refine ⟨D.det / (l * A.det), ?_⟩
  field_simp [hl, hA]
  nlinarith only [hd]

private theorem absorb_scale (r i j k : ℚ) :
    scaledNormal (r^2) i j k = normalMultiplier (r*i) (r*j) (r*k) := by
  unfold scaledNormal fromCenter normalMultiplier
  congr 1 <;> ring

private theorem factor_three (q : QuadraticMultiplier) :
    Factors 3 (form q) ↔ ∃ i j k : ℚ, q = normalMultiplier i j k := by
  constructor
  · intro hf
    obtain ⟨hD, hK⟩ := boundary hf
    have hrep := center_representation q
    obtain ⟨l, i, j, k, hs⟩ := centered_normal _ _ _ _ _ _ (hrep ▸ hD) (hrep ▸ hK)
    have hq := hrep.trans hs
    by_cases hl : l = 0
    · exact ⟨0, 0, 0, hq.trans (by simp [hl, scaledNormal, fromCenter, normalMultiplier])⟩
    by_cases hn : i = 0 ∧ j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hn
      exact ⟨0, 0, 0, hq.trans (by simp [scaledNormal, fromCenter, normalMultiplier])⟩
    obtain ⟨r, hr⟩ := square_scale hl hn (hq ▸ hf)
    exact ⟨r*i, r*j, r*k, hq.trans (hr ▸ absorb_scale r i j k)⟩
  · rintro ⟨i, j, k, rfl⟩
    have hq : scaledNormal 1 i j k = normalMultiplier i j k := by
      simp [scaledNormal, fromCenter, normalMultiplier]
    refine ⟨(normalMatrix i j k).mulVecLin, fun v => ?_⟩
    rw [← hq, normal_form, one_mul]
    rfl

private theorem three_criterion (s : Family) (q : QuadraticMultiplier) :
    SumOfSquaresWithin 3 (productPoly s q) ↔
      ∃ i j k : ℚ, s.multiplier q = normalMultiplier i j k :=
  (budget_factor s q 3).trans (factor_three _)

private theorem cycled_det (i j k : ℚ) :
    (multiplierMatrix (cycleMixed (normalMultiplier i j k))).det =
      eval ![i, j, k] cyclicChoiLam := by
  simp [multiplierMatrix, cycleMixed, normalMultiplier, cyclicChoiLam, Matrix.det_fin_three]
  ring

/-- Comparing the three diagonal entries recovers each squared coordinate.
The cycled mixed entries then force either two zeros or three equal squares. -/
private theorem cycled_normal (i j k : ℚ) :
    (∃ a b c : ℚ, cycleMixed (normalMultiplier i j k) = normalMultiplier a b c) ↔
      axisOrBodyDiagonal i j k := by
  constructor
  · rintro ⟨a, b, c, h⟩
    have hx := congrArg QuadraticMultiplier.xx h
    have hy := congrArg QuadraticMultiplier.yy h
    have hz := congrArg QuadraticMultiplier.zz h
    change j^2 + k^2 = b^2 + c^2 at hx
    change i^2 + k^2 = a^2 + c^2 at hy
    change i^2 + j^2 = a^2 + b^2 at hz
    have ha : a^2 = i^2 := by linarith only [hx, hy, hz]
    have hb : b^2 = j^2 := by linarith only [hx, hy, hz]
    have hc : c^2 = k^2 := by linarith only [hx, hy, hz]
    have hu := congrArg (fun q => q.yz ^ 2) h
    have hv := congrArg (fun q => q.zx ^ 2) h
    simp only [cycleMixed, normalMultiplier, mul_pow, neg_sq, ha, hb, hc] at hu hv
    have h₁ : j^2 * (i^2 - k^2) = 0 := by linear_combination hu
    have h₂ : k^2 * (j^2 - i^2) = 0 := by linear_combination hv
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · exact Or.inr (Or.inl ⟨hj, hk⟩)
      · have hh := (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hk)
        exact Or.inl ⟨by simpa [hj] using hh, hj⟩
    · have hik := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hj))
      by_cases hk : k = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hk, by simpa [hk] using hik⟩))
      · have hji := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hk))
        exact Or.inr (Or.inr (Or.inr ⟨hji.symm, hji.trans hik⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hij, hjk⟩)
    · exact ⟨0, 0, k, by simp [cycleMixed, normalMultiplier]⟩
    · exact ⟨i, 0, 0, by simp [cycleMixed, normalMultiplier]⟩
    · exact ⟨0, j, 0, by simp [cycleMixed, normalMultiplier]⟩
    · exact ⟨k, i, j, by simp [cycleMixed, normalMultiplier, hij, hjk]⟩

private theorem common_directions (i j k : ℚ) :
    SumOfSquaresWithin 3 ((normalMultiplier i j k).polynomial * cyclicChoiLam) ↔
      axisOrBodyDiagonal i j k :=
  (three_criterion .cyclic _).trans (cycled_normal i j k)

private theorem four_squares :
    SumOfSquaresWithin 4 ((normalMultiplier 1 1 0).polynomial * cyclicChoiLam) := by
  let x : TernaryPolynomial := X 0
  let y : TernaryPolynomial := X 1
  let z : TernaryPolynomial := X 2
  let a := x * z * (y ^ 2 - z ^ 2)
  let b := z ^ 2 * (x ^ 2 - y ^ 2)
  let c := y * z * (x ^ 2 - y ^ 2)
  let d := y ^ 2 * (x ^ 2 - z ^ 2)
  let e := x * y * (x ^ 2 - z ^ 2)
  refine ⟨![a + c, a, b, d - e], ?_⟩
  norm_num [a, b, c, d, e, normalMultiplier, QuadraticMultiplier.polynomial,
    cyclicChoiLam, x, y, z, Fin.sum_univ_succ, _root_.map_ofNat]
  ring

private theorem pad_budget {n k : ℕ} {p : TernaryPolynomial} (h : SumOfSquaresWithin n p)
    (hn : n ≤ k) : SumOfSquaresWithin k p := by
  induction k, hn using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨Fin.cons 0 f, by simpa [Fin.sum_univ_succ] using hf⟩

private theorem exact_lengths :
    let q := normalMultiplier 1 1 0
    IsLeast {n : ℕ | SumOfSquaresWithin n (q.polynomial * motzkin)} 3 ∧
    IsLeast {n : ℕ | SumOfSquaresWithin n (q.polynomial * cyclicChoiLam)} 4 := by
  let q := normalMultiplier 1 1 0
  refine ⟨⟨(three_criterion .motzkin q).mpr ⟨1, 1, 0, rfl⟩, ?_⟩, ⟨four_squares, ?_⟩⟩
  · intro n hn
    let col : Fin 3 → Fin 5 := ![0, 1, 4]
    have hd : ((gramMatrix q).submatrix col col).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      norm_num [q, col, gramMatrix, normalMultiplier, Matrix.submatrix_apply]
    have h := (gramMatrix q).rank_submatrix_le col col
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h
    exact h.trans (rank_bound ((budget_factor .motzkin q n).mp hn))
  · intro n hn
    by_contra! h
    have he := (common_directions 1 1 0).mp (pad_budget hn (by omega))
    norm_num [axisOrBodyDiagonal] at he

theorem solution : DeepDiveExpansionFollowup7Target := by
  exact ⟨fun q n => ⟨transfer .motzkin q n, transfer .cyclic q n⟩,
    fun q => ⟨cone_transfer .motzkin q, cone_transfer .cyclic q⟩,
    fun q => ⟨three_criterion .motzkin q, three_criterion .cyclic q⟩,
    fun i j k => ⟨cycled_det i j k, common_directions i j k⟩, exact_lengths⟩

end

end DeepDiveExpansionFollowup7
