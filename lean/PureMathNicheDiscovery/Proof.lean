module

public import PureMathNicheDiscovery.Target
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PureMathNicheDiscovery

noncomputable section

open MvPolynomial
open scoped BigOperators

/-- Values of the five basis quartics at a point of the ternary plane. -/
private def quartics {R : Type*} [CommRing R] (x y z : R) : Fin 5 → R :=
  ![-x * y * (x ^ 2 - y ^ 2), -x * z * (x ^ 2 - z ^ 2), (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - z ^ 2),
    -y * z * (y ^ 2 - z ^ 2), (y ^ 2 - z ^ 2) * (x ^ 2 - y ^ 2 - z ^ 2)]

private def octic {R : Type*} [CommRing R] (a b c d e f x y z : R) : R :=
  (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * (d * y * z + e * z * x + f * x * y)) *
    (x ^ 6 + y ^ 6 + z ^ 6 - (x ^ 4 * (y ^ 2 + z ^ 2) + y ^ 4 * (z ^ 2 + x ^ 2) + z ^ 4 * (x ^ 2 + y ^ 2)) + 3 * x ^ 2 * y ^ 2 * z ^ 2)

/-- Pairing of symmetric matrices with the off-diagonal entries listed once. -/
private def pairing {R : Type*} [CommRing R] (a b c d e f A B C D E F : R) : R :=
  a * A + b * B + c * C + 2 * (d * D + e * E + f * F)

private def pencil {R : Type*} [CommRing R] (a b c d e f : R) (h : Fin 5 → R) : R :=
  let u := h 0
  let v := h 1
  let w := h 2
  let s := h 3
  let t := h 4
  pairing a b c d e f (w ^ 2 + s ^ 2 - w * t) (v ^ 2 + w * t) (u ^ 2 + t ^ 2 - w * t)
    (u * v + s * t) (-u * s - v * w + v * t) (-u * w + v * s)

private theorem gram_identity {R : Type*} [CommRing R] (a b c d e f x y z : R) :
    pencil a b c d e f (quartics x y z) = octic a b c d e f x y z := by
  simp [quartics, pencil, pairing, octic]
  ring

/-- Entries of three times the trace-free part, with each off-diagonal entry counted twice. -/
private def centered (a b c d e f : ℚ) : Fin 9 → ℚ :=
  ![2 * a - b - c, 2 * b - a - c, 2 * c - a - b, 3 * d, 3 * d, 3 * e, 3 * e, 3 * f, 3 * f]

private theorem centered_dot (a b c d e f A B C D E F : ℚ) :
    (∑ i, centered a b c d e f i * centered A B C D E F i) =
      9 * pairing a b c d e f A B C D E F - 3 * (a + b + c) * (A + B + C) := by
  simp [centered, Fin.sum_univ_succ, pairing]
  ring

/-- Cauchy–Schwarz on trace-free matrices bounds the negative part of the pairing. -/
private theorem dual_pairing (a b c d e f A B C D E F : ℚ)
    (ht : 0 ≤ a + b + c)
    (hq : 2 * pairing a b c d e f a b c d e f ≤ (a + b + c) ^ 2)
    (hm : 0 ≤ A + B + C)
    (hk : pairing A B C D E F A B C D E F = (A + B + C) ^ 2) :
    0 ≤ pairing a b c d e f A B C D E F := by
  let T := a + b + c
  let m := A + B + C
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (centered a b c d e f) (centered A B C D E F)
  simp only [sq, centered_dot] at hcs
  have hq' : 9 * pairing a b c d e f a b c d e f - 3 * T * T ≤ 3 / 2 * T ^ 2 := by
    dsimp [T]; linarith only [hq]
  have hk' : 9 * pairing A B C D E F A B C D E F - 3 * m * m = 6 * m ^ 2 := by
    dsimp [m]; rw [hk]; ring
  change (9 * pairing a b c d e f A B C D E F - 3 * T * m) *
      (9 * pairing a b c d e f A B C D E F - 3 * T * m) ≤
      (9 * pairing a b c d e f a b c d e f - 3 * T * T) *
      (9 * pairing A B C D E F A B C D E F - 3 * m * m) at hcs
  rw [hk'] at hcs
  have bound := hcs.trans (mul_le_mul_of_nonneg_right hq' (by positivity))
  have hTm : 0 ≤ T * m := mul_nonneg ht hm
  by_contra! hn
  have hh : 3 * T * m < -(9 * pairing a b c d e f A B C D E F - 3 * T * m) := by linarith
  have hsq := mul_self_lt_mul_self (show 0 ≤ 3 * T * m by linarith only [hTm]) hh
  nlinarith only [bound, hsq]

private theorem pencil_nonneg (q : QuadraticMultiplier)
    (ht : 0 ≤ q.trace) (hd : 2 * q.traceOfSquare ≤ q.trace ^ 2) (h : Fin 5 → ℚ) :
    0 ≤ pencil q.xx q.yy q.zz q.yz q.zx q.xy h := by
  unfold pencil
  apply dual_pairing
  · exact ht
  · simpa only [pairing, QuadraticMultiplier.traceOfSquare, QuadraticMultiplier.trace, sq] using hd
  · nlinarith only [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2), sq_nonneg (h 3),
      sq_nonneg (h 4), sq_nonneg (h 2 - h 4)]
  · unfold pairing; ring

/-- Twice the symmetric Gram matrix, to keep all entries integral in the parameters. -/
private def gram {R : Type*} [CommRing R] (a b c d e f : R) : Matrix (Fin 5) (Fin 5) R :=
  !![2 * c, 2 * d, -2 * f, -2 * e, 0; 2 * d, 2 * b, -2 * e, 2 * f, 2 * e;
     -2 * f, -2 * e, 2 * a, 0, -a + b - c; -2 * e, 2 * f, 0, 2 * a, 2 * d; 0, 2 * e, -a + b - c, 2 * d, 2 * c]

private theorem gram_apply {R : Type*} [CommRing R] (a b c d e f : R) (h : Fin 5 → R) :
    dotProduct h ((gram a b c d e f).mulVec h) = 2 * pencil a b c d e f h := by
  simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pencil, pairing]
  ring

/-- For a nonnegative rational n/d, take n*d copies of the square of 1/d. -/
private theorem constant_sos (r : ℚ) (hr : 0 ≤ r) : IsSumSq (C r : TernaryPolynomial) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hr)
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have eqr : r = (n * r.den : ℕ) * ((r.den : ℚ)⁻¹ * (r.den : ℚ)⁻¹) := by
    calc
      r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
      _ = _ := by rw [hn]; push_cast; field_simp
  rw [eqr, map_mul, map_mul, map_natCast]
  exact (IsSumSq.natCast _).mul (.mul_self _)

private theorem realize_form (Q : QuadraticForm ℚ (Fin 5 → ℚ)) (hp : ∀ v, 0 ≤ Q v)
    (p : Fin 5 → TernaryPolynomial) (F : TernaryPolynomial)
    (hF : ∀ x, eval x F = Q (fun i => eval x (p i))) : IsSumSq F := by
  classical
  obtain ⟨w, ⟨E⟩⟩ := Q.equivalent_weightedSumSquares
  have hw (i) : 0 ≤ w i := by
    have hn := hp (E.symm (Pi.single i 1))
    rw [← E.map_app, E.apply_symm_apply, QuadraticMap.weightedSumSquares_apply] at hn
    simpa [Pi.single_apply, Finset.sum_ite_eq', smul_eq_mul] using hn
  let L (i) : TernaryPolynomial := ∑ j, C (E (Pi.single j 1) i) * p j
  have he (x) (i) : eval x (L i) = E (fun j => eval x (p j)) i := by
    let v := fun j => eval x (p j)
    have hv := congrFun (congrArg E (pi_eq_sum_univ' v)) i
    simpa [v, L, map_sum, Finset.sum_apply, mul_comm] using hv.symm
  have eqF : F = ∑ i, C (w i) * (L i * L i) := by
    apply MvPolynomial.funext
    intro x
    rw [hF, ← E.map_app, QuadraticMap.weightedSumSquares_apply]
    simp [map_sum, he, smul_eq_mul]
  rw [eqF]
  exact IsSumSq.sum fun i _ => (constant_sos _ (hw i)).mul (.mul_self _)

private theorem sufficient (q : QuadraticMultiplier)
    (ht : 0 ≤ q.trace) (hd : 2 * q.traceOfSquare ≤ q.trace ^ 2) :
    IsSumSq (q.polynomial * robinson) := by
  let M := gram q.xx q.yy q.zz q.yz q.zx q.xy
  let Q : QuadraticForm ℚ (Fin 5 → ℚ) := (1 / 2 : ℚ) • M.toQuadraticForm'
  have hQ (v) : Q v = pencil q.xx q.yy q.zz q.yz q.zx q.xy v := by
    change (1 / 2 : ℚ) * M.toBilin' v v = _
    rw [Matrix.toBilin'_apply', gram_apply]
    ring
  apply realize_form Q (fun v => (hQ v).symm ▸ pencil_nonneg q ht hd v)
    (quartics (X 0) (X 1) (X 2))
  intro x
  rw [hQ, ← show quartics (x 0) (x 1) (x 2) =
      (fun i => eval x (quartics (X 0) (X 1) (X 2) i)) from by
        funext i; fin_cases i <;> simp [quartics], gram_identity]
  simp [QuadraticMultiplier.polynomial, robinson, octic]

/-- Restriction to a line through the origin, with the scale kept as an indeterminate. -/
private def ray (x y z : ℝ) : TernaryPolynomial →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ))
    (fun i => Polynomial.C (![x, y, z] i) * Polynomial.X)

private theorem ray_octic (q : QuadraticMultiplier) (x y z : ℝ) :
    ray x y z (q.polynomial * robinson) =
      Polynomial.C (octic (q.xx : ℝ) q.yy q.zz q.yz q.zx q.xy x y z) * Polynomial.X ^ 8 := by
  simp [ray, QuadraticMultiplier.polynomial, robinson, octic, _root_.map_ofNat]
  ring

private theorem square_family {p : TernaryPolynomial} (h : IsSumSq p) :
    ∃ (n : ℕ) (f : Fin n → TernaryPolynomial), ∑ i, (f i) ^ 2 = p := by
  induction h with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨n, f, hf⟩ := ih
    exact ⟨n + 1, Fin.cases a f, by simp [Fin.sum_univ_succ, hf, ← pow_two]⟩

private theorem single_square_zero {n : ℕ} {f : Fin n → ℝ}
    (h : ∑ i, (f i) ^ 2 = 0) (i : Fin n) : f i = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp h i (Finset.mem_univ _)
  simpa using hi

/-- Strip one common factor of the scale from every square, up to the middle degree. -/
private theorem middle_coeff {n : ℕ} (k : ℕ) (p : Fin n → Polynomial ℝ) (a : ℝ)
    (h : ∑ i, (p i) ^ 2 = Polynomial.C a * Polynomial.X ^ (2 * k)) :
    ∑ i, ((p i).coeff k) ^ 2 = a := by
  induction k generalizing p with
  | zero =>
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval 0) h
  | succ k ih =>
    have hz : ∑ i, ((p i).coeff 0) ^ 2 = 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum] using
        congrArg (Polynomial.eval 0) h
    have hf i : Polynomial.X * (p i).divX = p i := by
      simpa [single_square_zero hz i] using Polynomial.X_mul_divX_add (p i)
    have hh : ∑ i, ((p i).divX) ^ 2 = Polynomial.C a * Polynomial.X ^ (2 * k) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℝ)))
      calc
        Polynomial.X ^ 2 * (∑ i, ((p i).divX) ^ 2) = ∑ i, (Polynomial.X * (p i).divX) ^ 2 := by
          simp [Finset.mul_sum, mul_pow]
        _ = Polynomial.C a * Polynomial.X ^ (2 * (k + 1)) := by simpa only [hf] using h
        _ = _ := by rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    simpa only [Polynomial.coeff_divX] using ih (fun i => (p i).divX) hh

private def exponents : Fin 15 → ℕ × ℕ × ℕ :=
  ![(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
    (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)]

private def quarticValue (c : Fin 15 → ℝ) (x y z : ℝ) : ℝ :=
  ∑ i, c i * (x ^ (exponents i).1 * y ^ (exponents i).2.1 * z ^ (exponents i).2.2)

private theorem ray_monomial (m : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℝ) :
    (ray x y z (monomial m r)).coeff 4 =
      if m 0 + m 1 + m 2 = 4 then (r : ℝ) * (x ^ (m 0) * y ^ (m 1) * z ^ (m 2)) else 0 := by
  have H : ray x y z (monomial m r) =
      Polynomial.C ((r : ℝ) * (x ^ (m 0) * y ^ (m 1) * z ^ (m 2))) * Polynomial.X ^ (m 0 + m 1 + m 2) := by
    unfold ray
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_succ, mul_pow, pow_add]
    ring
  simp only [H, Polynomial.coeff_C_mul_X_pow, @eq_comm ℕ 4 (m 0 + m 1 + m 2)]

private theorem quartic_part (p : TernaryPolynomial) :
    ∃ c : Fin 15 → ℝ, ∀ x y z, (ray x y z p).coeff 4 = quarticValue c x y z := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    by_cases hm : m 0 + m 1 + m 2 = 4
    · have table : ∀ i j k : Fin 5, i.val + j.val + k.val = 4 →
          ∃ l : Fin 15, exponents l = (i.val, j.val, k.val) := by decide
      obtain ⟨l, hl⟩ := table ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ ⟨m 2, by omega⟩ hm
      refine ⟨Pi.single l (r : ℝ), fun x y z => ?_⟩
      simp [ray_monomial, hm, quarticValue, Pi.single_apply, ite_mul, hl]
    · exact ⟨0, fun x y z => by simp [ray_monomial, hm, quarticValue]⟩
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨b + c, fun x y z => by simp [hb, hc, quarticValue, add_mul, Finset.sum_add_distrib]⟩

private theorem octic_quartics (q : QuadraticMultiplier) (h : IsSumSq (q.polynomial * robinson)) :
    ∃ (n : ℕ) (c : Fin n → Fin 15 → ℝ), ∀ x y z,
      ∑ i, (quarticValue (c i) x y z) ^ 2 = octic (q.xx : ℝ) q.yy q.zz q.yz q.zx q.xy x y z := by
  classical
  obtain ⟨n, p, hp⟩ := square_family h
  choose c hc using fun i => quartic_part (p i)
  refine ⟨n, c, fun x y z => ?_⟩
  simp_rw [← hc]
  apply middle_coeff
  simpa only [map_sum, map_pow, ray_octic] using congrArg (ray x y z) hp

private def linearValue (c h : Fin 5 → ℝ) : ℝ :=
  c 0 * h 0 + c 1 * h 1 + c 2 * h 2 + c 3 * h 3 + c 4 * h 4

private def freeCoeffs (c : Fin 15 → ℝ) : Fin 5 → ℝ := ![c 6, c 9, c 12, c 13, c 14]

/-- The ten point evaluations determine ten coefficients in terms of the other five. -/
private theorem quartic_coordinates (q : QuadraticMultiplier) (c : Fin 15 → ℝ)
    (hz : ∀ x y z, octic (q.xx : ℝ) q.yy q.zz q.yz q.zx q.xy x y z = 0 → quarticValue c x y z = 0)
    (x y z : ℝ) : quarticValue c x y z = linearValue (freeCoeffs c) (quartics x y z) := by
  have h0 := hz 0 1 1 (by norm_num [octic])
  have h1 := hz 0 1 (-1) (by norm_num [octic])
  have h2 := hz 1 0 1 (by norm_num [octic])
  have h3 := hz 1 0 (-1) (by norm_num [octic])
  have h4 := hz 1 1 0 (by norm_num [octic])
  have h5 := hz 1 1 1 (by norm_num [octic])
  have h6 := hz 1 1 (-1) (by norm_num [octic])
  have h7 := hz 1 (-1) 0 (by norm_num [octic])
  have h8 := hz 1 (-1) 1 (by norm_num [octic])
  have h9 := hz 1 (-1) (-1) (by norm_num [octic])
  norm_num [quarticValue, exponents, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨r0, r1, r2, r3, r4, r5, r7, r8, r10, r11⟩ :
      c 0 = c 12 ∧ c 1 = -c 6 ∧ c 2 = -c 9 ∧ c 3 = c 14 ∧ c 4 = 0 ∧
      c 5 = -c 12 - c 14 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 10 = -c 12 - c 14 ∧ c 11 = -c 13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp [quarticValue, exponents, Fin.sum_univ_succ, freeCoeffs, quartics, linearValue,
    r0, r1, r2, r3, r4, r5, r7, r8, r10, r11]
  ring

private def products (h : Fin 5 → ℝ) : Fin 15 → ℝ :=
  ![h 0 ^ 2, h 0 * h 1, h 0 * h 2, h 0 * h 3, h 0 * h 4, h 1 ^ 2, h 1 * h 2, h 1 * h 3,
    h 1 * h 4, h 2 ^ 2, h 2 * h 3, h 2 * h 4, h 3 ^ 2, h 3 * h 4, h 4 ^ 2]

private def quadraticValue (c : Fin 15 → ℝ) (v : Fin 5 → ℝ) := dotProduct c (products v)

private def squareCoeffs (c : Fin 5 → ℝ) : Fin 15 → ℝ :=
  ![c 0 ^ 2, 2 * c 0 * c 1, 2 * c 0 * c 2, 2 * c 0 * c 3, 2 * c 0 * c 4, c 1 ^ 2, 2 * c 1 * c 2, 2 * c 1 * c 3,
    2 * c 1 * c 4, c 2 ^ 2, 2 * c 2 * c 3, 2 * c 2 * c 4, c 3 ^ 2, 2 * c 3 * c 4, c 4 ^ 2]

private theorem square_expansion (c v : Fin 5 → ℝ) :
    quadraticValue (squareCoeffs c) v = (linearValue c v) ^ 2 := by
  simp [quadraticValue, dotProduct, products, Fin.sum_univ_succ, squareCoeffs, linearValue]
  ring

private def pencilCoeffs (a b c d e f : ℝ) : Fin 15 → ℝ :=
  ![c, 2 * d, -2 * f, -2 * e, 0, b, -2 * e, 2 * f, 2 * e, a, 0, -a + b - c, a, 2 * d, c]

private theorem pencil_expansion (a b c d e f : ℝ) (v : Fin 5 → ℝ) :
    quadraticValue (pencilCoeffs a b c d e f) v = pencil a b c d e f v := by
  simp [quadraticValue, dotProduct, products, Fin.sum_univ_succ, pencilCoeffs, pencil, pairing]
  ring

/-- These fifteen evaluations distinguish the fifteen products of the five quartics. -/
private theorem gram_unique (c : Fin 15 → ℝ)
    (h : ∀ x y z, quadraticValue c (quartics x y z) = 0) : c = 0 := by
  have h0 := h 0 0 1
  have h1 := h 0 1 0
  have h2 := h 1 0 0
  have h3 := h 0 1 (-2)
  have h4 := h 0 1 2
  have h5 := h 0 2 (-1)
  have h6 := h 1 (-2) 0
  have h7 := h 1 0 (-2)
  have h8 := h 1 0 2
  have h9 := h 1 2 0
  have h10 := h 2 (-1) 0
  have h11 := h 2 0 (-1)
  have h12 := h 1 (-2) (-1)
  have h13 := h 1 (-1) (-2)
  have h14 := h 2 (-1) (-1)
  norm_num [quadraticValue, dotProduct, products, quartics, Fin.sum_univ_succ]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  funext i
  fin_cases i <;> norm_num <;>
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem necessary_pencil (q : QuadraticMultiplier) (h : IsSumSq (q.polynomial * robinson))
    (v : Fin 5 → ℝ) : 0 ≤ pencil (q.xx : ℝ) q.yy q.zz q.yz q.zx q.xy v := by
  classical
  obtain ⟨n, c, hc⟩ := octic_quartics q h
  have hb i := quartic_coordinates q (c i) (fun x y z hz =>
    single_square_zero ((hc x y z).trans hz) i)
  let S (j : Fin 15) := ∑ i, squareCoeffs (freeCoeffs (c i)) j
  have hS (u : Fin 5 → ℝ) : quadraticValue S u = ∑ i, (linearValue (freeCoeffs (c i)) u) ^ 2 := by
    simp only [← square_expansion, quadraticValue, dotProduct, S, Finset.sum_mul]
    rw [Finset.sum_comm]
  let G := pencilCoeffs (q.xx : ℝ) q.yy q.zz q.yz q.zx q.xy
  have eqSG : S - G = 0 := by
    apply gram_unique
    intro x y z
    rw [quadraticValue, sub_dotProduct]
    change quadraticValue S _ - quadraticValue G _ = 0
    rw [hS, pencil_expansion, gram_identity, ← hc]
    simp_rw [hb]
    ring
  have eq := sub_eq_zero.mp eqSG
  rw [← pencil_expansion]
  change 0 ≤ quadraticValue G v
  rw [← eq, hS]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private def discriminant {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2 + 2 * (d ^ 2 + e ^ 2 + f ^ 2))

set_option maxHeartbeats 1600000 in
/-- The two factors are the determinant of the multiplier and its trace discriminant. -/
private theorem gram_det (a b c d e f : ℝ) :
    (gram a b c d e f).det =
      8 * (a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2) * discriminant a b c d e f := by
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply]
  norm_num [gram, Fin.succAbove, discriminant]
  ring

private theorem identity_pencil_pos (v : Fin 5 → ℝ) (hv : v ≠ 0) :
    0 < pencil 1 1 1 0 0 0 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  have hp : 0 < ∑ j, (v j) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  simp [Fin.sum_univ_succ] at hp
  unfold pencil pairing
  nlinarith only [hp, sq_nonneg (v 2 - v 4), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3)]

/-- Every point on the segment toward the identity, after the initial point, is definite. -/
private theorem mix_posDef (a b c d e f t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ v, 0 ≤ pencil a b c d e f v) :
    (gram ((1 - t) * a + t) ((1 - t) * b + t) ((1 - t) * c + t) ((1 - t) * d) ((1 - t) * e) ((1 - t) * f)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, gram]
  · intro v hv
    rw [star_trivial, gram_apply]
    have he : pencil ((1 - t) * a + t) ((1 - t) * b + t) ((1 - t) * c + t) ((1 - t) * d) ((1 - t) * e) ((1 - t) * f) v =
        (1 - t) * pencil a b c d e f v + t * pencil 1 1 1 0 0 0 v := by
      unfold pencil pairing
      ring
    rw [he]
    have h₁ := mul_nonneg (sub_nonneg.mpr ht') (h v)
    have h₂ := mul_pos ht (identity_pencil_pos v hv)
    linarith

/-- A negative discriminant would give a singular matrix inside the definite segment. -/
private theorem necessary_discriminant (a b c d e f : ℝ) (h : ∀ v, 0 ≤ pencil a b c d e f v) :
    0 ≤ discriminant a b c d e f := by
  by_contra! hn
  let D (t : ℝ) := discriminant ((1 - t) * a + t) ((1 - t) * b + t) ((1 - t) * c + t)
    ((1 - t) * d) ((1 - t) * e) ((1 - t) * f)
  have h0 : D 0 < 0 := by simpa [D] using hn
  have h1 : 0 ≤ D 1 := by norm_num [D, discriminant]
  have hc : Continuous D := by dsimp [D, discriminant]; fun_prop
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (D 0) (D 1) from ⟨h0.le, h1⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun he => by subst t; linarith)
  have hdet := (mix_posDef a b c d e f t htpos ht.2 h).det_pos
  rw [gram_det] at hdet
  change _ * D t > 0 at hdet
  rw [hz, mul_zero] at hdet
  exact (lt_irrefl _ hdet)

private theorem necessary (q : QuadraticMultiplier) (h : IsSumSq (q.polynomial * robinson)) :
    0 ≤ q.trace ∧ 2 * q.traceOfSquare ≤ q.trace ^ 2 := by
  have hp := necessary_pencil q h
  have ha := hp ![0, 0, 1, 0, 0]
  have hb := hp ![0, 1, 0, 0, 0]
  have hc := hp ![1, 0, 0, 0, 0]
  norm_num [pencil, pairing] at ha hb hc
  have ht : 0 ≤ q.trace := add_nonneg (add_nonneg ha hb) hc
  have hd := necessary_discriminant _ _ _ _ _ _ hp
  unfold discriminant at hd
  constructor
  · exact ht
  · unfold QuadraticMultiplier.traceOfSquare QuadraticMultiplier.trace
    exact_mod_cast (sub_nonneg.mp hd)

theorem solution : PureMathNicheDiscoveryTarget := by
  intro q
  exact ⟨necessary q, fun ⟨ht, hd⟩ => sufficient q ht hd⟩

end

end PureMathNicheDiscovery
