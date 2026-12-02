module

public import DeepDiveExpansionFollowup3.Target
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.SumFourSquares

@[expose] public section

namespace DeepDiveExpansionFollowup3

noncomputable section

open MvPolynomial PureMathNicheDiscovery
open scoped BigOperators

private abbrev V (n : ℕ) := Fin n → ℚ

/-- A factor keeps one coordinate for every square in the given budget. -/
private def Factors {n : ℕ} (k : ℕ) (F : V n → ℚ) : Prop :=
  ∃ L : V n →ₗ[ℚ] V k, ∀ v, dotProduct (L v) (L v) = F v

/-- Values of the five basis quartics at a point of the ternary plane. -/
private def quartics {R : Type*} [CommRing R] (x y z : R) : Fin 5 → R :=
  ![-x * y * (x ^ 2 - y ^ 2), -x * z * (x ^ 2 - z ^ 2), (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - z ^ 2),
    -y * z * (y ^ 2 - z ^ 2), (y ^ 2 - z ^ 2) * (x ^ 2 - y ^ 2 - z ^ 2)]

private def octicValue {R : Type*} [CommRing R] (a b c d e f x y z : R) : R :=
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
    pencil a b c d e f (quartics x y z) = octicValue a b c d e f x y z := by
  simp [quartics, pencil, pairing, octicValue]
  ring

private abbrev form (q : QuadraticMultiplier) := pencil q.xx q.yy q.zz q.yz q.zx q.xy

/-- Restriction to a line through the origin, with the scale kept as an indeterminate. -/
private def ray (x y z : ℚ) : TernaryPolynomial →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom (Polynomial.C)
    (fun i => Polynomial.C (![x, y, z] i) * Polynomial.X)

private theorem ray_octic (q : QuadraticMultiplier) (x y z : ℚ) :
    ray x y z (q.polynomial * robinson) =
      Polynomial.C (octicValue q.xx q.yy q.zz q.yz q.zx q.xy x y z) * Polynomial.X ^ 8 := by
  simp [ray, QuadraticMultiplier.polynomial, robinson, octicValue, _root_.map_ofNat]
  ring

private theorem single_square_zero {n : ℕ} {f : Fin n → ℚ}
    (h : ∑ i, (f i) ^ 2 = 0) (i : Fin n) : f i = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp h i (Finset.mem_univ _)
  simpa using hi

/-- Strip one common factor of the scale from every square, up to the middle degree. -/
private theorem middle_coeff {n : ℕ} (k : ℕ) (p : Fin n → Polynomial ℚ) (a : ℚ)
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
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)))
      calc
        Polynomial.X ^ 2 * (∑ i, ((p i).divX) ^ 2) = ∑ i, (Polynomial.X * (p i).divX) ^ 2 := by
          simp [Finset.mul_sum, mul_pow]
        _ = Polynomial.C a * Polynomial.X ^ (2 * (k + 1)) := by simpa only [hf] using h
        _ = _ := by rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    simpa only [Polynomial.coeff_divX] using ih (fun i => (p i).divX) hh

private def exponents : Fin 15 → ℕ × ℕ × ℕ :=
  ![(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
    (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)]

private def quarticValue (c : Fin 15 → ℚ) (x y z : ℚ) : ℚ :=
  ∑ i, c i * (x ^ (exponents i).1 * y ^ (exponents i).2.1 * z ^ (exponents i).2.2)

private theorem ray_monomial (m : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℚ) :
    (ray x y z (monomial m r)).coeff 4 =
      if m 0 + m 1 + m 2 = 4 then r * (x ^ (m 0) * y ^ (m 1) * z ^ (m 2)) else 0 := by
  have H : ray x y z (monomial m r) =
      Polynomial.C (r * (x ^ (m 0) * y ^ (m 1) * z ^ (m 2))) * Polynomial.X ^ (m 0 + m 1 + m 2) := by
    unfold ray
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_succ, mul_pow, pow_add]
    ring
  simp only [H, Polynomial.coeff_C_mul_X_pow, @eq_comm ℕ 4 (m 0 + m 1 + m 2)]

private theorem quartic_part (p : TernaryPolynomial) :
    ∃ c : Fin 15 → ℚ, ∀ x y z, (ray x y z p).coeff 4 = quarticValue c x y z := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    by_cases hm : m 0 + m 1 + m 2 = 4
    · have table : ∀ i j k : Fin 5, i.val + j.val + k.val = 4 →
          ∃ l : Fin 15, exponents l = (i.val, j.val, k.val) := by decide
      obtain ⟨l, hl⟩ := table ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ ⟨m 2, by omega⟩ hm
      refine ⟨Pi.single l r, fun x y z => ?_⟩
      simp [ray_monomial, hm, quarticValue, Pi.single_apply, ite_mul, hl]
    · exact ⟨0, fun x y z => by simp [ray_monomial, hm, quarticValue]⟩
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨b + c, fun x y z => by simp [hb, hc, quarticValue, add_mul, Finset.sum_add_distrib]⟩

private theorem octic_quartics (q : QuadraticMultiplier) {k : ℕ}
    (h : SumOfSquaresWithin k (octic q)) :
    ∃ c : Fin k → Fin 15 → ℚ, ∀ x y z,
      ∑ i, (quarticValue (c i) x y z) ^ 2 = octicValue q.xx q.yy q.zz q.yz q.zx q.xy x y z := by
  classical
  obtain ⟨p, hp⟩ := h
  choose c hc using fun i => quartic_part (p i)
  refine ⟨c, fun x y z => ?_⟩
  simp_rw [← hc]
  apply middle_coeff
  simpa only [octic, map_sum, map_pow, ray_octic] using congrArg (ray x y z) hp.symm

private def linearValue (c h : Fin 5 → ℚ) : ℚ :=
  c 0 * h 0 + c 1 * h 1 + c 2 * h 2 + c 3 * h 3 + c 4 * h 4

private def freeCoeffs (c : Fin 15 → ℚ) : Fin 5 → ℚ := ![c 6, c 9, c 12, c 13, c 14]

/-- The ten point evaluations determine ten coefficients in terms of the other five. -/
private theorem quartic_coordinates (q : QuadraticMultiplier) (c : Fin 15 → ℚ)
    (hz : ∀ x y z, octicValue q.xx q.yy q.zz q.yz q.zx q.xy x y z = 0 → quarticValue c x y z = 0)
    (x y z : ℚ) : quarticValue c x y z = linearValue (freeCoeffs c) (quartics x y z) := by
  have h0 := hz 0 1 1 (by norm_num [octicValue])
  have h1 := hz 0 1 (-1) (by norm_num [octicValue])
  have h2 := hz 1 0 1 (by norm_num [octicValue])
  have h3 := hz 1 0 (-1) (by norm_num [octicValue])
  have h4 := hz 1 1 0 (by norm_num [octicValue])
  have h5 := hz 1 1 1 (by norm_num [octicValue])
  have h6 := hz 1 1 (-1) (by norm_num [octicValue])
  have h7 := hz 1 (-1) 0 (by norm_num [octicValue])
  have h8 := hz 1 (-1) 1 (by norm_num [octicValue])
  have h9 := hz 1 (-1) (-1) (by norm_num [octicValue])
  norm_num [quarticValue, exponents, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨r0, r1, r2, r3, r4, r5, r7, r8, r10, r11⟩ :
      c 0 = c 12 ∧ c 1 = -c 6 ∧ c 2 = -c 9 ∧ c 3 = c 14 ∧ c 4 = 0 ∧
      c 5 = -c 12 - c 14 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 10 = -c 12 - c 14 ∧ c 11 = -c 13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp [quarticValue, exponents, Fin.sum_univ_succ, freeCoeffs, quartics, linearValue,
    r0, r1, r2, r3, r4, r5, r7, r8, r10, r11]
  ring

private def products (h : Fin 5 → ℚ) : Fin 15 → ℚ :=
  ![h 0 ^ 2, h 0 * h 1, h 0 * h 2, h 0 * h 3, h 0 * h 4, h 1 ^ 2, h 1 * h 2, h 1 * h 3,
    h 1 * h 4, h 2 ^ 2, h 2 * h 3, h 2 * h 4, h 3 ^ 2, h 3 * h 4, h 4 ^ 2]

private def quadraticValue (c : Fin 15 → ℚ) (v : Fin 5 → ℚ) := dotProduct c (products v)

private def squareCoeffs (c : Fin 5 → ℚ) : Fin 15 → ℚ :=
  ![c 0 ^ 2, 2 * c 0 * c 1, 2 * c 0 * c 2, 2 * c 0 * c 3, 2 * c 0 * c 4, c 1 ^ 2, 2 * c 1 * c 2, 2 * c 1 * c 3,
    2 * c 1 * c 4, c 2 ^ 2, 2 * c 2 * c 3, 2 * c 2 * c 4, c 3 ^ 2, 2 * c 3 * c 4, c 4 ^ 2]

private theorem square_expansion (c v : Fin 5 → ℚ) :
    quadraticValue (squareCoeffs c) v = (linearValue c v) ^ 2 := by
  simp [quadraticValue, dotProduct, products, Fin.sum_univ_succ, squareCoeffs, linearValue]
  ring

private def pencilCoeffs (a b c d e f : ℚ) : Fin 15 → ℚ :=
  ![c, 2 * d, -2 * f, -2 * e, 0, b, -2 * e, 2 * f, 2 * e, a, 0, -a + b - c, a, 2 * d, c]

private theorem pencil_expansion (a b c d e f : ℚ) (v : Fin 5 → ℚ) :
    quadraticValue (pencilCoeffs a b c d e f) v = pencil a b c d e f v := by
  simp [quadraticValue, dotProduct, products, Fin.sum_univ_succ, pencilCoeffs, pencil, pairing]
  ring

/-- These fifteen evaluations distinguish the fifteen products of the five quartics. -/
private theorem gram_unique (c : Fin 15 → ℚ)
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

/-- The fifteen product coefficients reconstruct the same rational form for every certificate. -/
private theorem budget_iff_factor (q : QuadraticMultiplier) (k : ℕ) :
    SumOfSquaresWithin k (octic q) ↔ Factors k (form q) := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := octic_quartics q h
    have hb i := quartic_coordinates q (c i) (fun x y z hz =>
      single_square_zero ((hc x y z).trans hz) i)
    let S (j : Fin 15) := ∑ i, squareCoeffs (freeCoeffs (c i)) j
    have hS (u : V 5) : quadraticValue S u = ∑ i, (linearValue (freeCoeffs (c i)) u) ^ 2 := by
      simp only [← square_expansion, quadraticValue, dotProduct, S, Finset.sum_mul]
      rw [Finset.sum_comm]
    let G := pencilCoeffs q.xx q.yy q.zz q.yz q.zx q.xy
    have eqSG : S - G = 0 := by
      apply gram_unique
      intro x y z
      rw [quadraticValue, sub_dotProduct]
      change quadraticValue S _ - quadraticValue G _ = 0
      rw [hS, pencil_expansion, gram_identity, ← hc]
      simp_rw [hb]
      ring
    let M : Matrix (Fin k) (Fin 5) ℚ := fun i => freeCoeffs (c i)
    refine ⟨M.mulVecLin, fun v => ?_⟩
    have hrow (i) : M.mulVecLin v i = linearValue (freeCoeffs (c i)) v := by
      change dotProduct (freeCoeffs (c i)) v = _
      simp [dotProduct, Fin.sum_univ_succ, linearValue]
      ring
    change _ = pencil _ _ _ _ _ _ _
    rw [← pencil_expansion]
    change _ = quadraticValue G v
    rw [← sub_eq_zero.mp eqSG, hS]
    simp [dotProduct, hrow, sq]
  · rintro ⟨L, hL⟩
    let p := quartics (X 0 : TernaryPolynomial) (X 1) (X 2)
    let f (i : Fin k) : TernaryPolynomial := ∑ j, C (L (Pi.single j 1) i) * p j
    refine ⟨f, ?_⟩
    apply MvPolynomial.funext
    intro x
    let v := quartics (x 0) (x 1) (x 2)
    have hp (j) : eval x (p j) = v j := by
      fin_cases j <;> simp [p, v, quartics]
    have hf (i) : eval x (f i) = L v i := by
      have hh := congrFun (congrArg L (pi_eq_sum_univ' v)) i
      simpa [f, map_sum, hp, Finset.sum_apply, mul_comm] using hh.symm
    rw [map_sum]
    simp only [sq, map_mul, hf]
    change _ = dotProduct (L v) (L v)
    rw [hL, form, gram_identity]
    simp [octic, QuadraticMultiplier.polynomial, robinson, octicValue]

/-- Pull a factor along an invertible linear change of its variables. -/
private theorem factors_change {n k : ℕ} {F G : V n → ℚ} (T : V n →ₗ[ℚ] V n)
    (onto : Function.Surjective T) (h : ∀ v, F v = G (T v)) :
    Factors k F ↔ Factors k G := by
  let E := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.comp E.symm.toLinearMap, fun v => ?_⟩
    change dotProduct (L (E.symm v)) (L (E.symm v)) = G v
    rw [hL, h]
    exact congrArg G (E.apply_symm_apply v)
  · rintro ⟨L, hL⟩
    exact ⟨L.comp T, fun v => (hL (T v)).trans (h v).symm⟩

/-- The five quartic coordinates parametrize the symmetric trace-zero matrices. -/
private def traceFree (v : V 5) : Matrix3 :=
  !![v 4, v 0, -v 1; v 0, v 2 - v 4, v 3; -v 1, v 3, -v 2]

private def coordinates (Y : Matrix3) : V 5 := ![Y 0 1, -Y 0 2, -Y 2 2, Y 1 2, Y 0 0]

private theorem coordinates_traceFree (v : V 5) : coordinates (traceFree v) = v := by
  funext i
  fin_cases i <;> simp [coordinates, traceFree]

private theorem traceFree_coordinates (Y : Matrix3) (hs : Y.transpose = Y) (ht : Y.trace = 0) :
    traceFree (coordinates Y) = Y := by
  have symm (i j : Fin 3) : Y j i = Y i j := congrFun (congrFun hs i) j
  have tr : Y 0 0 + (Y 1 1 + Y 2 2) = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coordinates, traceFree] <;>
    linarith only [tr, symm 0 1, symm 0 2, symm 1 2]

private def turn (U A : Matrix3) : Matrix3 := U * A * U.transpose

private theorem turn_mul (U : Matrix3) (h : U.transpose * U = 1) (A B : Matrix3) :
    turn U A * turn U B = turn U (A * B) := by
  calc
    _ = U * (A * ((U.transpose * U) * B)) * U.transpose := by simp only [turn, Matrix.mul_assoc]
    _ = _ := by rw [h, one_mul, turn]

private theorem turn_trace (U : Matrix3) (h : U.transpose * U = 1) (A : Matrix3) :
    (turn U A).trace = A.trace := by
  rw [turn, Matrix.trace_mul_cycle, h, one_mul]

private theorem turn_back (U : Matrix3) (h : U.transpose * U = 1) (A : Matrix3) :
    turn U.transpose (turn U A) = A := by
  calc
    _ = (U.transpose * U) * A * (U.transpose * U) := by
      simp only [turn, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by simp [h]

private theorem turn_symm (U A : Matrix3) (ha : A.transpose = A) :
    (turn U A).transpose = turn U A := by
  simp only [turn, Matrix.transpose_mul, Matrix.transpose_transpose, ha, Matrix.mul_assoc]

private theorem multiplier_conjugate (q : QuadraticMultiplier) (U : Matrix3) :
    multiplierMatrix (conjugate q U) = turn U.transpose (multiplierMatrix q) := by
  have hs : (multiplierMatrix q).transpose = multiplierMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let M := U.transpose * multiplierMatrix q * U
  have hm : M.transpose = M := by
    simpa only [turn, Matrix.transpose_transpose, M] using turn_symm U.transpose _ hs
  have symm (i j : Fin 3) : M j i = M i j := congrFun (congrFun hm i) j
  change multiplierMatrix ⟨M 0 0, M 1 1, M 2 2, M 1 2, M 2 0, M 0 1⟩ = M
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact symm _ _

private def traceForm (Q Y : Matrix3) : ℚ :=
  (Q.trace * (Y * Y).trace - 2 * (Q * (Y * Y)).trace) / 2

private theorem form_trace (q : QuadraticMultiplier) (v : V 5) :
    form q v = traceForm (multiplierMatrix q) (traceFree v) := by
  simp [form, pencil, pairing, traceForm, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ, traceFree, multiplierMatrix]
  ring

private theorem traceForm_turn (U : Matrix3) (h : U.transpose * U = 1) (Q Y : Matrix3) :
    traceForm (turn U Q) (turn U Y) = traceForm Q Y := by
  simp only [traceForm, turn_mul U h, turn_trace U h]

private def turnCoordinates (U : Matrix3) : V 5 →ₗ[ℚ] V 5 where
  toFun v := coordinates (turn U (traceFree v))
  map_add' x y := by
    have h : traceFree (x + y) = traceFree x + traceFree y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceFree] <;> ring
    rw [h, turn, mul_add, add_mul]
    ext i
    fin_cases i <;> simp [coordinates, turn, add_comm]
  map_smul' r x := by
    have h : traceFree (r • x) = r • traceFree x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceFree]
      ring
    rw [h, turn, Matrix.mul_smul, Matrix.smul_mul]
    ext i
    fin_cases i <;> simp [coordinates, turn]

private theorem turnCoordinates_spec (U : Matrix3) (hu : U.transpose * U = 1) (v : V 5) :
    traceFree (turnCoordinates U v) = turn U (traceFree v) := by
  apply traceFree_coordinates
  · apply turn_symm
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [turn_trace U hu]
    simp [traceFree, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
    ring

private theorem conjugate_budget (q : QuadraticMultiplier) (U : Matrix3)
    (hu : U.transpose * U = 1) (k : ℕ) :
    SumOfSquaresWithin k (octic (conjugate q U)) ↔ SumOfSquaresWithin k (octic q) := by
  have hv : U.transpose.transpose * U.transpose = 1 := mul_eq_one_comm.mp hu
  rw [budget_iff_factor, budget_iff_factor]
  apply factors_change (turnCoordinates U)
  · intro v
    refine ⟨turnCoordinates U.transpose v, ?_⟩
    change coordinates (turn U (traceFree (turnCoordinates U.transpose v))) = v
    rw [turnCoordinates_spec _ hv]
    simpa only [Matrix.transpose_transpose, coordinates_traceFree] using
      congrArg coordinates (turn_back U.transpose hv (traceFree v))
  · intro v
    rw [form_trace, form_trace, turnCoordinates_spec _ hu, multiplier_conjugate]
    have e := traceForm_turn U hu (turn U.transpose (multiplierMatrix q)) (traceFree v)
    rw [show turn U (turn U.transpose (multiplierMatrix q)) = multiplierMatrix q from
      turn_back U.transpose hv _] at e
    exact e.symm

private def normalForm (scale t : ℚ) (v : V 5) : ℚ :=
  scale * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) + t * v 4 ^ 2

/-- Complete the square in the two even quartic coordinates. -/
private def triangleChange (a b c : ℚ) : V 5 →ₗ[ℚ] V 5 where
  toFun v := ![c * v 0, b * v 1, a * v 3,
    a * v 2 + ((b ^ 2 - a ^ 2 - c ^ 2) / (2 * a)) * v 4, v 4 / (2 * a)]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private theorem triangle_factors {k : ℕ} (scale a b c : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    Factors k (form (diagonalMultiplier scale a b c)) ↔
      Factors k (normalForm scale (scale * heron a b c)) := by
  apply factors_change (triangleChange a b c)
  · intro v
    refine ⟨![v 0 / c, v 1 / b, (v 3 - (b ^ 2 - a ^ 2 - c ^ 2) * v 4) / a,
      v 2 / a, (2 * a) * v 4], ?_⟩
    funext i
    fin_cases i <;> simp [triangleChange] <;> field_simp
    ring
  · intro v
    simp [form, pencil, pairing, diagonalMultiplier, triangleChange, normalForm, heron]
    field_simp
    ring

private theorem rational_four_squares (r : ℚ) (hr : 0 ≤ r) :
    ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = r := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hr)
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (n * r.den)
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hh : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 = (n : ℚ) * r.den := by
    exact_mod_cast h
  refine ⟨a / (r.den : ℚ), b / (r.den : ℚ), c / (r.den : ℚ), d / (r.den : ℚ), ?_⟩
  calc
    _ = (n : ℚ) / r.den := by rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div,
                                 ← add_div, hh]; field_simp
    _ = r := by simpa [hn] using r.num_div_den

/-- Quaternion multiplication absorbs the rational scale on the first four coordinates. -/
private def quaternionChange (a b c d : ℚ) : V 5 →ₗ[ℚ] V 5 where
  toFun v := ![a * v 0 - b * v 1 - c * v 2 - d * v 3,
    b * v 0 + a * v 1 - d * v 2 + c * v 3,
    c * v 0 + d * v 1 + a * v 2 - b * v 3,
    d * v 0 - c * v 1 + b * v 2 + a * v 3, v 4]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private theorem scale_factors {k : ℕ} (scale t : ℚ) (hs : 0 < scale) :
    Factors k (normalForm scale t) ↔ Factors k (normalForm 1 t) := by
  obtain ⟨a, b, c, d, habcd⟩ := rational_four_squares scale hs.le
  let T := quaternionChange a b c d
  have hn (s : ℚ) (v : V 5) : normalForm scale s v = normalForm 1 s (T v) := by
    rw [← habcd]
    simp [normalForm, T, quaternionChange]
    ring
  apply factors_change T _ (hn t)
  apply LinearMap.injective_iff_surjective.mp
  apply (injective_iff_map_eq_zero T).mpr
  intro v hv
  have h : scale * dotProduct v v = normalForm scale scale v := by
    simp [dotProduct, Fin.sum_univ_succ, normalForm]
    ring
  rw [hn, hv] at h
  simp [normalForm, hs.ne'] at h
  exact h

/-- The unit columns and the remaining column of a factor of the diagonal form. -/
private def Frame (n k : ℕ) (t : ℚ) : Prop :=
  ∃ (u : Fin n → V k) (w : V k),
    (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
    (∀ i, dotProduct (u i) w = 0) ∧ dotProduct w w = t

private theorem normal_factor_frame (k : ℕ) (t : ℚ) :
    Factors k (normalForm 1 t) ↔ Frame 4 k t := by
  constructor
  · rintro ⟨L, hL⟩
    have hb (x y : V 5) : dotProduct (L x) (L y) =
        x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + t * x 4 * y 4 := by
      have hh := hL (x + y)
      simp only [map_add, add_dotProduct, dotProduct_add, hL, dotProduct_comm (L y) (L x),
        normalForm, Pi.add_apply, one_mul] at hh
      linarith only [hh]
    refine ⟨fun i => L (Pi.single i.castSucc 1), L (Pi.single 4 1), ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [hb, Pi.single_apply, Fin.ext_iff]
    · intro i
      fin_cases i <;> norm_num [hb, Pi.single_apply, Fin.ext_iff]
    · norm_num [hb, Pi.single_apply, Fin.ext_iff]
  · rintro ⟨u, w, hu, hw, ht⟩
    let col (j : Fin 5) (a : V k) : V 5 →ₗ[ℚ] V k := (LinearMap.proj j).smulRight a
    let L := col 0 (u 0) + col 1 (u 1) + col 2 (u 2) + col 3 (u 3) + col 4 w
    have hwu (i) : dotProduct w (u i) = 0 := by rw [dotProduct_comm, hw]
    refine ⟨L, fun v => ?_⟩
    simp only [L, col, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hw, hwu, ht]
    norm_num [normalForm]
    ring

/-- A rational reflection carries a unit vector to any other unit vector. -/
private theorem align_unit {k : ℕ} (u e : V k) (hu : dotProduct u u = 1)
    (he : dotProduct e e = 1) :
    ∃ R : V k → V k, R u = e ∧ ∀ v w, dotProduct (R v) (R w) = dotProduct v w := by
  by_cases h : u = e
  · exact ⟨id, h, fun _ _ => rfl⟩
  let d := u - e
  have hd : dotProduct d d ≠ 0 := fun hz => h (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz))
  let R (v : V k) := v - (2 * dotProduct d v / dotProduct d d) • d
  refine ⟨R, ?_, ?_⟩
  · have ha : 2 * dotProduct d u = dotProduct d d := by
      simp only [d, sub_dotProduct, dotProduct_sub, hu, he, dotProduct_comm e u]
      ring
    change u - (2 * dotProduct d u / dotProduct d d) • d = e
    rw [ha, div_self hd, one_smul]
    exact sub_sub_cancel u e
  · intro v w
    simp only [R, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v d]
    field_simp
    ring

private theorem dot_cons {k : ℕ} (a b : ℚ) (v w : V k) :
    dotProduct (Fin.cons a v) (Fin.cons b w) = a * b + dotProduct v w := by
  simp [dotProduct, Fin.sum_univ_succ]

private theorem dot_tail {k : ℕ} (v w : V (k + 1)) (hv : v 0 = 0) :
    dotProduct (fun j : Fin k => v j.succ) (fun j : Fin k => w j.succ) = dotProduct v w := by
  simp [dotProduct, Fin.sum_univ_succ, hv]

private theorem frame_step (n k : ℕ) (t : ℚ) : Frame (n + 1) (k + 1) t ↔ Frame n k t := by
  let e : V (k + 1) := Fin.cons 1 0
  have head (v : V (k + 1)) : dotProduct e v = v 0 := by
    simp [e, dotProduct, Fin.sum_univ_succ]
  have h0 (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  constructor
  · rintro ⟨u, w, hu, hw, ht⟩
    obtain ⟨R, he, hR⟩ := align_unit (u 0) e (by simp [hu]) (by simp [head, e])
    have hzero (v : V (k + 1)) (hv : dotProduct (u 0) v = 0) : R v 0 = 0 := by
      rw [← head (R v), ← he, hR, hv]
    have hz (i : Fin n) : R (u i.succ) 0 = 0 := hzero _ (by simp [hu, h0])
    refine ⟨fun i j => R (u i.succ) j.succ, fun j => R w j.succ, ?_, ?_, ?_⟩
    · intro i j
      rw [dot_tail _ _ (hz i), hR, hu]
      simp
    · intro i
      rw [dot_tail _ _ (hz i), hR, hw]
    · rw [dot_tail _ _ (hzero w (hw 0)), hR, ht]
  · rintro ⟨u, w, hu, hw, ht⟩
    refine ⟨Fin.cons e (fun i => Fin.cons 0 (u i)), Fin.cons 0 w, ?_, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [e, dot_cons, hu, h0]
    · intro i
      cases i using Fin.cases <;> simp [e, dot_cons, hw]
    · simp [dot_cons, ht]

private theorem frame_iff (n k : ℕ) (t : ℚ) :
    Frame n k t ↔ n ≤ k ∧ SumOfSquaresWithin (k - n) t := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.zero_le, Nat.sub_zero, true_and]
    constructor
    · rintro ⟨_, w, _, _, ht⟩
      exact ⟨w, by simpa [dotProduct, sq] using ht.symm⟩
    · rintro ⟨w, ht⟩
      exact ⟨Fin.elim0, w, fun i => i.elim0, fun i => i.elim0, by simpa [dotProduct, sq] using ht.symm⟩
  | succ n ih =>
    cases k with
    | zero =>
      constructor
      · rintro ⟨u, _, h, _⟩
        have hh := h 0 0
        norm_num [dotProduct] at hh
      · rintro ⟨hle, _⟩
        omega
    | succ k =>
      rw [frame_step, ih]
      simp

private theorem diagonal_budget (scale a b c : ℚ) (hs : 0 < scale) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    SumOfSquaresWithin k (octic (diagonalMultiplier scale a b c)) ↔
      4 ≤ k ∧ SumOfSquaresWithin (k - 4) (scale * heron a b c) := by
  rw [budget_iff_factor, triangle_factors scale a b c ha hb hc, scale_factors _ _ hs,
    normal_factor_frame, frame_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Modulo eight, a three-square representation of seven times a square has all
four coordinates even. The finite computation also covers an even denominator. -/
private theorem parity_table : ∀ a b c d : ZMod 8,
    a ^ 2 + b ^ 2 + c ^ 2 = 7 * d ^ 2 →
    a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 := by
  decide

private theorem even_from_residue (a : ℤ) (ha : (a : ZMod 8).val % 2 = 0) : 2 ∣ a := by
  have hv := ZMod.val_intCast (n := 8) a
  omega

private theorem no_integral_three (m d : ℕ) (hd : 0 < d) (a b c : ℤ) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ (16 * (m : ℤ) ^ 2 - 1) * (d : ℤ) ^ 2 := by
  induction d using Nat.strong_induction_on generalizing a b c with
  | ind d ih =>
    intro h
    have hr : (a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 2 + (c : ZMod 8) ^ 2 =
        (16 * (m : ZMod 8) ^ 2 - 1) * (d : ZMod 8) ^ 2 := by
      have hcast := congrArg (fun x : ℤ => (x : ZMod 8)) h
      push_cast at hcast
      exact hcast
    have h7 : (16 : ZMod 8) * (m : ZMod 8) ^ 2 - 1 = 7 := by
      rw [show (16 : ZMod 8) = 0 by decide, zero_mul, zero_sub]
      decide
    rw [h7] at hr
    obtain ⟨ha, hb, hc, hden⟩ := parity_table _ _ _ _ hr
    obtain ⟨x, hx⟩ := even_from_residue a ha
    obtain ⟨y, hy⟩ := even_from_residue b hb
    obtain ⟨z, hz⟩ := even_from_residue c hc
    have hdiv : 2 ∣ d := by
      have hval := ZMod.val_natCast (n := 8) d
      omega
    obtain ⟨e, he⟩ := hdiv
    apply ih e (by omega) (by omega) x y z
    rw [hx, hy, hz, he] at h
    push_cast at h
    linarith only [h]

private theorem no_rational_three (m : ℕ) : ¬ SumOfSquaresWithin 3 (16 * (m : ℚ) ^ 2 - 1) := by
  rintro ⟨v, hv⟩
  let x := v 0
  let y := v 1
  let z := v 2
  have h : x ^ 2 + y ^ 2 + z ^ 2 = 16 * (m : ℚ) ^ 2 - 1 := by
    simpa [x, y, z, Fin.sum_univ_succ, add_assoc] using hv.symm
  let D := x.den * y.den * z.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  let A : ℤ := x.num * y.den * z.den
  let B : ℤ := x.den * y.num * z.den
  let C' : ℤ := (x.den : ℤ) * y.den * z.num
  have num (r : ℚ) : (r.num : ℚ) = r * r.den :=
    (div_eq_iff (by exact_mod_cast r.den_nz)).mp r.num_div_den
  have ha : (A : ℚ) = x * (D : ℚ) := by
    simp only [A, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, num x]
    ring
  have hb : (B : ℚ) = y * (D : ℚ) := by
    simp only [B, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, num y]
    ring
  have hc : (C' : ℚ) = z * (D : ℚ) := by
    simp only [C', D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, num z]
    ring
  have hh : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 + (C' : ℚ) ^ 2 =
      (16 * (m : ℚ) ^ 2 - 1) * (D : ℚ) ^ 2 := by
    rw [ha, hb, hc]
    linear_combination (D : ℚ) ^ 2 * h
  apply no_integral_three m D hD A B C'
  exact_mod_cast hh

private theorem scalar_pad {n k : ℕ} {t : ℚ} (h : SumOfSquaresWithin n t) (hn : n ≤ k) :
    SumOfSquaresWithin k t := by
  induction k, hn using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨Fin.cons 0 v, by simpa [Fin.sum_univ_succ] using hv⟩

private theorem even_minimum (n : ℕ) (hn : 0 < n) (he : Even n) :
    IsLeast {k : ℕ | SumOfSquaresWithin k (octic (diagonalMultiplier 1 1 n n))} 8 := by
  obtain ⟨m, hm⟩ := he
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have budget := diagonal_budget 1 1 n n (by norm_num) (by norm_num) hnq hnq
  have hher : heron 1 (n : ℚ) n = 16 * (m : ℚ) ^ 2 - 1 := by
    rw [hm]
    push_cast
    unfold heron
    ring
  have hpos : 0 ≤ heron 1 (n : ℚ) n := by
    have hl : (1 : ℚ) ≤ n := by exact_mod_cast hn
    rw [show heron 1 (n : ℚ) n = (1 + n + n : ℚ) * (-1 + n + n) by unfold heron; ring]
    apply mul_nonneg <;> linarith
  constructor
  · apply (budget 8).mpr
    refine ⟨by decide, ?_⟩
    obtain ⟨a, b, c, d, hs⟩ := rational_four_squares _ hpos
    exact ⟨![a, b, c, d], by simpa [Fin.sum_univ_succ, add_assoc] using hs.symm⟩
  · intro k hk
    obtain ⟨_, hs⟩ := (budget k).mp hk
    by_contra! hlt
    have h3 := scalar_pad hs (show k - 4 ≤ 3 by omega)
    exact no_rational_three m (by simpa [hher] using h3)

theorem solution : DeepDiveExpansionFollowup3Target :=
  ⟨conjugate_budget, diagonal_budget, even_minimum⟩

end

end DeepDiveExpansionFollowup3
