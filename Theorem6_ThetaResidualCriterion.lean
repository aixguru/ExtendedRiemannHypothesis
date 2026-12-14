module

public import Mathlib
public import Theorem6_ThetaSpectrum

@[expose] public section

/-! The sign of the full theta integral on nonzero residual polynomials. -/

open Complex Filter MeasureTheory Polynomial Set
open scoped ComplexConjugate Topology

noncomputable section
namespace Wells.ThetaResidualCriterion

open ThetaSpectrum XiHadamard

private def evaluate (z : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom z

@[simp] private theorem evaluate_C (z : ℂ) (r : ℝ) : evaluate z (C r) = r :=
  eval₂_C _ _

@[simp] private theorem evaluate_X (z : ℂ) : evaluate z X = z := eval₂_X _ _

private theorem evaluate_ofReal (r : ℝ) (p : ℝ[X]) :
    evaluate (r:ℂ) p = Complex.ofReal (p.eval r) :=
  eval₂_at_apply Complex.ofRealHom r

private theorem evaluate_as_eval (z : ℂ) (p : ℝ[X]) :
    evaluate z p = (p.map Complex.ofRealHom).eval z := by
  simp [evaluate, eval_map]

private theorem evaluate_conj (p : ℝ[X]) (z : ℂ) :
    evaluate (conj z) p = conj (evaluate z p) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, evaluate_C, evaluate_X, Complex.conj_ofReal]

private theorem evaluate_bound (p : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖evaluate z p‖ ≤ B := by
  have hc : Continuous (fun z : ℂ => ‖evaluate z p‖) := by
    simp_rw [evaluate_as_eval]
    exact (p.map Complex.ofRealHom).continuous.norm
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0:ℂ) 1).image hc).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
  exact (hB ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right], rfl⟩).trans (le_max_right _ _)

private def mirrorFactor (b : ℂ) : ℝ[X] := X^2 - C (2*b.re)*X + C (normSq b)

private theorem twice_re_sub (b : ℂ) : (↑(2*b.re) : ℂ) - b = conj b := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem evaluate_mirrorFactor (b z : ℂ) :
    evaluate z (mirrorFactor b) = (z-b)*(z-conj b) := by
  have h := twice_re_sub b
  have hb : (↑(2*b.re) : ℂ) = b + conj b := by linear_combination h
  rw [mirrorFactor, map_add, map_sub, map_mul, map_pow, evaluate_X, evaluate_C, evaluate_C,
    hb, ← mul_conj]
  ring

/-- A real polynomial equal to one at a mirror pair and small on a disk around zero. -/
private def dampingPolynomial (b : ℂ) : ℝ[X] :=
  X * (C (2*b.re) - X) * C ((normSq b)⁻¹)

private theorem evaluate_damping_at_pair {b : ℂ} (hb : b ≠ 0) :
    evaluate b (dampingPolynomial b) = 1 := by
  simp only [dampingPolynomial, map_sub, map_mul, evaluate_X, evaluate_C,
    twice_re_sub, mul_conj, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ (normSq_pos.mpr hb).ne', Complex.ofReal_one]

private theorem evaluate_damping_small {b z : ℂ} (hb : b ≠ 0) (hz : ‖z‖ ≤ ‖b‖ / 4) :
    ‖evaluate z (dampingPolynomial b)‖ ≤ 3/4 := by
  have hR : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have htwo : ‖(↑(2*b.re) : ℂ)‖ ≤ 2 * ‖b‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact abs_re_le_norm b
  have ha : ‖(↑(2*b.re) : ℂ) - z‖ ≤ 3 * ‖b‖ :=
    (norm_sub_le _ _).trans (by linarith)
  rw [dampingPolynomial, map_mul, map_mul, map_sub, evaluate_X, evaluate_C, evaluate_C,
    norm_mul, norm_mul, Complex.ofReal_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (normSq_nonneg b), ← Complex.sq_norm, ← div_eq_mul_inv,
    div_le_iff₀ (sq_pos_of_pos hR)]
  calc
    ‖z‖ * ‖(↑(2*b.re) : ℂ) - z‖ ≤ (‖b‖ / 4) * (3 * ‖b‖) := by gcongr
    _ = 3/4 * ‖b‖^2 := by ring

private theorem evaluate_damping_sharp {b z : ℂ} (hb : b ≠ 0) (hz : ‖z‖ ≤ ‖b‖ / 4) :
    ‖evaluate z (dampingPolynomial b)‖ ≤ 9/16 := by
  have hR : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have htwo : ‖(↑(2*b.re) : ℂ)‖ ≤ 2 * ‖b‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact abs_re_le_norm b
  have ha : ‖(↑(2*b.re) : ℂ) - z‖ ≤ (9/4 : ℝ) * ‖b‖ :=
    (norm_sub_le _ _).trans (by linarith)
  rw [dampingPolynomial, map_mul, map_mul, map_sub, evaluate_X, evaluate_C, evaluate_C,
    norm_mul, norm_mul, Complex.ofReal_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (normSq_nonneg b), ← Complex.sq_norm, ← div_eq_mul_inv,
    div_le_iff₀ (sq_pos_of_pos hR)]
  calc
    ‖z‖ * ‖(↑(2*b.re) : ℂ) - z‖ ≤ (‖b‖ / 4) * ((9/4 : ℝ) * ‖b‖) := by gcongr
    _ = 9/16 * ‖b‖^2 := by ring

/-- Real affine interpolation at one nonreal atom. Conjugation fixes the coefficients. -/
private theorem affine_interpolation {b : ℂ} (hb : b.im ≠ 0) (u : ℂ) :
    ∃ L : ℝ[X], evaluate b L = u := by
  let k := u.im / b.im
  refine ⟨C (u.re-k*b.re) + C k * X, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re, k]
  · simp [Complex.mul_im, k, hb]

private def spectralTerm (w : ℝ) (a : ℂ) (p : ℝ[X]) : ℝ :=
  w * ((a * evaluate a p)^2).re

private theorem spectralTerm_bound {w B : ℝ} {a : ℂ} {p : ℝ[X]}
    (hw : 0 ≤ w) (hB : ‖evaluate a p‖ ≤ B) :
    ‖spectralTerm w a p‖ ≤ B^2 * (w * ‖a‖^2) := by
  rw [spectralTerm, norm_mul, Real.norm_of_nonneg hw]
  have h := mul_le_mul_of_nonneg_left (abs_re_le_norm ((a * evaluate a p)^2)) hw
  change w * ‖((a * evaluate a p)^2).re‖ ≤ _ at h
  refine h.trans ?_
  rw [norm_pow, norm_mul, mul_pow]
  calc
    w * (‖a‖^2 * ‖evaluate a p‖^2) ≤ w * (‖a‖^2 * B^2) := by gcongr
    _ = _ := by ring

private theorem spectralTerm_summable {ι : Type*} {w : ι → ℝ} {a : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Summable (fun i => w i * ‖a i‖^2))
    (p : ℝ[X]) : Summable (fun i => spectralTerm (w i) (a i) p) := by
  obtain ⟨B, _, hB⟩ := evaluate_bound p
  exact Summable.of_norm_bounded (hs.mul_left (B^2))
    (fun i => spectralTerm_bound (hw i) (hB (a i) (ha i)))

/-- A nonreal mirror pair forces a negative value of the complete spectral form.
The polynomial kills the other large nodes, and a power of a real quadratic suppresses the tail. -/
private theorem negative_residual_of_nonreal_atom {ι : Type*} {w : ι → ℝ} {a : ι → ℂ}
    (hw : ∀ i, 1 ≤ w i) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Summable (fun i => w i * ‖a i‖^2))
    (j : ι) (hj : (a j).im ≠ 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ (∑' i, spectralTerm (w i) (a i) p) < 0 := by
  classical
  let b := a j
  have hb : b ≠ 0 := fun h => hj (by rw [← show b = a j from rfl, h, zero_im])
  have hR : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hw0 (i : ι) : 0 ≤ w i := zero_le_one.trans (hw i)
  have hF : ∀ᶠ i in cofinite, ‖a i‖ < ‖b‖/4 := by
    filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const
      (sq_pos_of_pos (div_pos hR (by norm_num : (0:ℝ) < 4)))] with i hi
    by_contra! hlarge
    have h₁ : (‖b‖/4)^2 ≤ ‖a i‖^2 := by gcongr
    have h₂ : ‖a i‖^2 ≤ w i * ‖a i‖^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (sq_nonneg ‖a i‖)
    exact (not_lt_of_ge (h₁.trans h₂)) hi
  let s : Finset ι := (eventually_cofinite.mp hF).toFinset
  let others := s.filter (fun i => a i ≠ b ∧ a i ≠ conj b)
  let G : ℝ[X] := ∏ i ∈ others, mirrorFactor (a i)
  have hG (z : ℂ) : evaluate z G = ∏ i ∈ others, (z-a i)*(z-conj (a i)) := by
    rw [show evaluate z G = ∏ i ∈ others, evaluate z (mirrorFactor (a i)) by
      exact map_prod (evaluate z) _ _]
    simp_rw [evaluate_mirrorFactor]
  have hGb : evaluate b G ≠ 0 := by
    rw [hG]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    refine mul_ne_zero (sub_ne_zero.mpr hn.1.symm) (sub_ne_zero.mpr fun h => hn.2 ?_)
    simpa only [conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  obtain ⟨L, hL⟩ := affine_interpolation hj (I / (b * evaluate b G))
  let H := G * L
  have hval : b * evaluate b H = I := by
    change b * evaluate b (G*L) = I
    rw [map_mul, hL, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hb hGb)]
  obtain ⟨B, hB0, hB⟩ := evaluate_bound H
  let P (n : ℕ) := H * dampingPolynomial b ^ n
  let δ (n : ℕ) := (B * (3/4:ℝ)^n)^2
  have hP (n : ℕ) : b * evaluate b (P n) = I := by
    simp [P, evaluate_damping_at_pair hb, hval]
  have hPc (n : ℕ) : conj b * evaluate (conj b) (P n) = -I := by
    rw [evaluate_conj, ← map_mul, hP, conj_I]
  have hzero (n : ℕ) (i : ι) (hi : i ∈ others) : evaluate (a i) (P n) = 0 := by
    have hGi : evaluate (a i) G = 0 := by
      rw [hG]
      exact Finset.prod_eq_zero hi (by simp)
    simp [P, H, hGi]
  have hsmall (n : ℕ) (i : ι) (hi : ‖a i‖ < ‖b‖/4) :
      ‖evaluate (a i) (P n)‖ ≤ B * (3/4:ℝ)^n := by
    rw [show evaluate (a i) (P n) = evaluate (a i) H * (evaluate (a i) (dampingPolynomial b))^n by
      simp [P], norm_mul, norm_pow]
    exact mul_le_mul (hB (a i) (ha i))
      (pow_le_pow_left₀ (norm_nonneg _) (evaluate_damping_small hb hi.le) _) (by positivity) hB0
  have hpoint (n : ℕ) (i : ι) : spectralTerm (w i) (a i) (P n) ≤
      (if i = j then -w j else 0) + δ n * (w i * ‖a i‖^2) := by
    have hδ : 0 ≤ δ n * (w i * ‖a i‖^2) := mul_nonneg (sq_nonneg _) (mul_nonneg (hw0 i) (sq_nonneg _))
    by_cases hij : i = j
    · subst i
      simp only [spectralTerm, ← show b = a j from rfl, hP, I_sq, neg_re, one_re, mul_neg, mul_one,
        if_pos rfl]
      exact le_add_of_nonneg_right hδ
    simp only [if_neg hij, zero_add]
    by_cases hi : ‖a i‖ < ‖b‖/4
    · exact (le_abs_self _).trans (spectralTerm_bound (hw0 i) (hsmall n i hi))
    · have hs : i ∈ s := (eventually_cofinite.mp hF).mem_toFinset.mpr hi
      by_cases hb₁ : a i = b
      · simp only [spectralTerm, hb₁, hP, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₁] using hδ)
      by_cases hb₂ : a i = conj b
      · simp only [spectralTerm, hb₂, hPc, neg_sq, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₂] using hδ)
      simp [spectralTerm, hzero n i (Finset.mem_filter.mpr ⟨hs,hb₁,hb₂⟩), hδ]
  have hlim : Tendsto (fun n => -w j + δ n * ∑' i, w i * ‖a i‖^2) atTop (𝓝 (-w j)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)
    convert tendsto_const_nhds.add (((tendsto_const_nhds.mul hpow).pow 2).mul_const
      (∑' i, w i * ‖a i‖^2)) using 1
    simp
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (neg_lt_zero.mpr (zero_lt_one.trans_le (hw j)))).exists
  refine ⟨P n, fun h => (I_ne_zero (by simpa [h] using (hP n).symm)), lt_of_le_of_lt ?_ hn⟩
  have hk : Summable (fun i : ι => if i = j then -w j else 0) := hasSum_ite_eq _ _ |>.summable
  refine (Summable.tsum_le_tsum (hpoint n) (spectralTerm_summable hw0 ha hs _)
    (hk.add (hs.mul_left (δ n)))).trans_eq ?_
  rw [hk.tsum_add (hs.mul_left (δ n)), tsum_ite_eq, Summable.tsum_mul_left _ hs]

/-- Quantitative version of the separation argument: the same polynomial family works
for every damping exponent. This bounds the residual by a negative target term
plus an explicit geometric multiple of the full summable squared mass. -/
private theorem quantitative_residual_of_nonreal_atom {ι : Type*} {w : ι → ℝ} {a : ι → ℂ}
    (hw : ∀ i, 1 ≤ w i) (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Summable (fun i => w i * ‖a i‖^2))
    (j : ι) (hj : (a j).im ≠ 0) :
    ∃ (H : ℝ[X]) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ,
      let p := H * dampingPolynomial (a j)^n
      p ≠ 0 ∧ (∑' i, spectralTerm (w i) (a i) p) ≤
        -w j + (B * (9/16:ℝ)^n)^2 * (∑' i, w i * ‖a i‖^2) := by
  classical
  let b := a j
  have hb : b ≠ 0 := fun h => hj (by rw [← show b = a j from rfl, h, zero_im])
  have hR : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hw0 (i : ι) : 0 ≤ w i := zero_le_one.trans (hw i)
  have hF : ∀ᶠ i in cofinite, ‖a i‖ < ‖b‖/4 := by
    filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const
      (sq_pos_of_pos (div_pos hR (by norm_num : (0:ℝ) < 4)))] with i hi
    by_contra! hlarge
    have h₁ : (‖b‖/4)^2 ≤ ‖a i‖^2 := by gcongr
    have h₂ : ‖a i‖^2 ≤ w i * ‖a i‖^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (sq_nonneg ‖a i‖)
    exact (not_lt_of_ge (h₁.trans h₂)) hi
  let s : Finset ι := (eventually_cofinite.mp hF).toFinset
  let others := s.filter (fun i => a i ≠ b ∧ a i ≠ conj b)
  let G : ℝ[X] := ∏ i ∈ others, mirrorFactor (a i)
  have hG (z : ℂ) : evaluate z G = ∏ i ∈ others, (z-a i)*(z-conj (a i)) := by
    rw [show evaluate z G = ∏ i ∈ others, evaluate z (mirrorFactor (a i)) by
      exact map_prod (evaluate z) _ _]
    simp_rw [evaluate_mirrorFactor]
  have hGb : evaluate b G ≠ 0 := by
    rw [hG]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    refine mul_ne_zero (sub_ne_zero.mpr hn.1.symm) (sub_ne_zero.mpr fun h => hn.2 ?_)
    simpa only [conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  obtain ⟨L, hL⟩ := affine_interpolation hj (I / (b * evaluate b G))
  let H := G * L
  have hval : b * evaluate b H = I := by
    change b * evaluate b (G*L) = I
    rw [map_mul, hL, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hb hGb)]
  obtain ⟨B, hB0, hB⟩ := evaluate_bound H
  let P (n : ℕ) := H * dampingPolynomial b ^ n
  let δ (n : ℕ) := (B * (9/16:ℝ)^n)^2
  have hP (n : ℕ) : b * evaluate b (P n) = I := by
    simp [P, evaluate_damping_at_pair hb, hval]
  have hPc (n : ℕ) : conj b * evaluate (conj b) (P n) = -I := by
    rw [evaluate_conj, ← map_mul, hP, conj_I]
  have hzero (n : ℕ) (i : ι) (hi : i ∈ others) : evaluate (a i) (P n) = 0 := by
    have hGi : evaluate (a i) G = 0 := by
      rw [hG]
      exact Finset.prod_eq_zero hi (by simp)
    simp [P, H, hGi]
  have hsmall (n : ℕ) (i : ι) (hi : ‖a i‖ < ‖b‖/4) :
      ‖evaluate (a i) (P n)‖ ≤ B * (9/16:ℝ)^n := by
    rw [show evaluate (a i) (P n) = evaluate (a i) H * (evaluate (a i) (dampingPolynomial b))^n by
      simp [P], norm_mul, norm_pow]
    exact mul_le_mul (hB (a i) (ha i))
      (pow_le_pow_left₀ (norm_nonneg _) (evaluate_damping_sharp hb hi.le) _) (by positivity) hB0
  have hpoint (n : ℕ) (i : ι) : spectralTerm (w i) (a i) (P n) ≤
      (if i = j then -w j else 0) + δ n * (w i * ‖a i‖^2) := by
    have hδ : 0 ≤ δ n * (w i * ‖a i‖^2) := mul_nonneg (sq_nonneg _) (mul_nonneg (hw0 i) (sq_nonneg _))
    by_cases hij : i = j
    · subst i
      simp only [spectralTerm, ← show b = a j from rfl, hP, I_sq, neg_re, one_re, mul_neg, mul_one,
        if_pos rfl]
      exact le_add_of_nonneg_right hδ
    simp only [if_neg hij, zero_add]
    by_cases hi : ‖a i‖ < ‖b‖/4
    · exact (le_abs_self _).trans (spectralTerm_bound (hw0 i) (hsmall n i hi))
    · have hs : i ∈ s := (eventually_cofinite.mp hF).mem_toFinset.mpr hi
      by_cases hb₁ : a i = b
      · simp only [spectralTerm, hb₁, hP, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₁] using hδ)
      by_cases hb₂ : a i = conj b
      · simp only [spectralTerm, hb₂, hPc, neg_sq, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₂] using hδ)
      simp [spectralTerm, hzero n i (Finset.mem_filter.mpr ⟨hs,hb₁,hb₂⟩), hδ]
  refine ⟨H, B, hB0, ?_⟩
  intro n
  change P n ≠ 0 ∧ (∑' i, spectralTerm (w i) (a i) (P n)) ≤
    -w j + δ n * (∑' i, w i * ‖a i‖^2)
  refine ⟨fun h => I_ne_zero (by simpa [h] using (hP n).symm), ?_⟩
  have hk : Summable (fun i : ι => if i = j then -w j else 0) := hasSum_ite_eq _ _ |>.summable
  refine (Summable.tsum_le_tsum (hpoint n) (spectralTerm_summable hw0 ha hs _)
    (hk.add (hs.mul_left (δ n)))).trans_eq ?_
  rw [hk.tsum_add (hs.mul_left (δ n)), tsum_ite_eq, Summable.tsum_mul_left _ hs]

/-- The explicit uniform bound on the interpolant on the unit disk.
The window contains the competing nodes, not the target conjugate pair. -/
private def finiteWindowConstant {ι : Type*} (a : ι → ℂ) (j : ι) (s : Finset ι) : ℝ :=
  let b := a j
  let u := I / (b * ∏ i ∈ s, (b - a i) * (b - conj (a i)))
  let k := u.im / b.im
  (4:ℝ)^s.card * (‖u.re - k*b.re‖ + ‖k‖)

/-- With a specified finite window, every damping exponent has an explicit
degree bound and an error constant expressed entirely in the spectral data. -/
private theorem bounded_degree_residual_of_nonreal_atom {ι : Type*} {w : ι → ℝ} {a : ι → ℂ}
    (hw : ∀ i, 1 ≤ w i) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hs : Summable (fun i => w i * ‖a i‖^2))
    (j : ι) (hj : (a j).im ≠ 0) (s : Finset ι)
    (hsep : ∀ i ∈ s, a i ≠ a j ∧ a i ≠ conj (a j))
    (hcover : ∀ i, ‖a j‖/4 ≤ ‖a i‖ → a i ≠ a j → a i ≠ conj (a j) → i ∈ s)
    (T : ℝ) (hT : (∑' i, w i * ‖a i‖^2) ≤ T) (n : ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*n ∧
      (∑' i, spectralTerm (w i) (a i) p) ≤
        -w j + (finiteWindowConstant a j s * (9/16:ℝ)^n)^2 * T := by
  classical
  let b := a j
  have hb : b ≠ 0 := fun h => hj (by rw [← show b = a j from rfl, h, zero_im])
  have hw0 (i : ι) : 0 ≤ w i := zero_le_one.trans (hw i)
  let G : ℝ[X] := ∏ i ∈ s, mirrorFactor (a i)
  have hG (z : ℂ) : evaluate z G = ∏ i ∈ s, (z-a i)*(z-conj (a i)) := by
    rw [show evaluate z G = ∏ i ∈ s, evaluate z (mirrorFactor (a i)) by
      exact map_prod (evaluate z) _ _]
    simp_rw [evaluate_mirrorFactor]
  have hGb : evaluate b G ≠ 0 := by
    rw [hG]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hn := hsep i hi
    refine mul_ne_zero (sub_ne_zero.mpr hn.1.symm) (sub_ne_zero.mpr fun h => hn.2 ?_)
    simpa only [conj_conj] using (congrArg (starRingEnd ℂ) h).symm
  let u := I / (b * ∏ i ∈ s, (b-a i)*(b-conj (a i)))
  let k := u.im / b.im
  let L : ℝ[X] := C (u.re-k*b.re) + C k * X
  have hL : evaluate b L = u := by
    apply Complex.ext
    · simp [L, Complex.mul_re, k]
    · simp [L, Complex.mul_im, k, hj, b]
  let H := G * L
  have hu : u = I / (b * evaluate b G) := by
    rw [hG]
  have hval : b * evaluate b H = I := by
    change b * evaluate b (G*L) = I
    rw [map_mul, hL, hu, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hb hGb)]
  let B := finiteWindowConstant a j s
  have hB0 : 0 ≤ B := by
    dsimp [B, finiteWindowConstant]
    positivity
  have hGbound (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖evaluate z G‖ ≤ (4:ℝ)^s.card := by
    rw [hG, Complex.norm_prod]
    calc
      _ ≤ ∏ i ∈ s, (4:ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_mul]
        have h1 : ‖z-a i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [ha i])
        have h2 : ‖z-conj (a i)‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [Complex.norm_conj]
          linarith [ha i])
        calc
          _ ≤ (2:ℝ)*2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
          _ = 4 := by norm_num)
      _ = _ := by simp
  have hLbound (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖evaluate z L‖ ≤ ‖u.re-k*b.re‖ + ‖k‖ := by
    simp only [L, map_add, map_mul, evaluate_C, evaluate_X]
    calc
      _ ≤ ‖((u.re-k*b.re : ℝ) : ℂ)‖ + ‖(k:ℂ)*z‖ := norm_add_le _ _
      _ = ‖u.re-k*b.re‖ + ‖k‖ * ‖z‖ := by simp only [norm_mul, Complex.norm_real]
      _ ≤ _ := add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg k))
  have hB (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖evaluate z H‖ ≤ B := by
    change ‖evaluate z (G*L)‖ ≤ (4:ℝ)^s.card * (‖u.re-k*b.re‖+‖k‖)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hGbound z hz) (hLbound z hz) (norm_nonneg _) (by positivity)
  have hmirror (i : ι) : (mirrorFactor (a i)).natDegree ≤ 2 := by
    unfold mirrorFactor
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have hGdeg : G.natDegree ≤ 2*s.card := by
    calc
      _ ≤ ∑ i ∈ s, (mirrorFactor (a i)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ i ∈ s, (2:ℕ) := Finset.sum_le_sum (fun i _ => hmirror i)
      _ = _ := by simp [Nat.mul_comm]
  have hLdeg : L.natDegree ≤ 1 := by
    change (C (u.re-k*b.re) + C k * X : ℝ[X]).natDegree ≤ 1
    apply natDegree_add_le_of_degree_le
    · change (C (u.re-k*b.re) : ℝ[X]).natDegree ≤ 1
      simp only [natDegree_C]
      omega
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hDdeg : (dampingPolynomial b).natDegree ≤ 2 := by
    unfold dampingPolynomial
    have hdiff : (C (2*b.re) - (X : ℝ[X])).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      change max (C (2*b.re) : ℝ[X]).natDegree (X : ℝ[X]).natDegree ≤ 1
      simp only [natDegree_C, natDegree_X]
      omega
    calc
      _ ≤ ((X : ℝ[X]) * (C (2*b.re) - X)).natDegree := natDegree_mul_C_le _ _
      _ ≤ (X : ℝ[X]).natDegree + (C (2*b.re) - (X : ℝ[X])).natDegree := natDegree_mul_le
      _ ≤ 2 := by rw [natDegree_X]; omega
  have hHdeg : H.natDegree ≤ 2*s.card+1 := natDegree_mul_le_of_le hGdeg hLdeg
  let P (n : ℕ) := H * dampingPolynomial b ^ n
  let δ (n : ℕ) := (B * (9/16:ℝ)^n)^2
  have hPdeg (n : ℕ) : (P n).natDegree ≤ 2*s.card+1+2*n := by
    have h := natDegree_mul_le_of_le hHdeg (natDegree_pow_le_of_le n hDdeg)
    simpa [P, Nat.mul_comm] using h
  have hP (n : ℕ) : b * evaluate b (P n) = I := by
    simp [P, evaluate_damping_at_pair hb, hval]
  have hPc (n : ℕ) : conj b * evaluate (conj b) (P n) = -I := by
    rw [evaluate_conj, ← map_mul, hP, conj_I]
  have hzero (n : ℕ) (i : ι) (hi : i ∈ s) : evaluate (a i) (P n) = 0 := by
    have hGi : evaluate (a i) G = 0 := by
      rw [hG]
      exact Finset.prod_eq_zero hi (by simp)
    simp [P, H, hGi]
  have hsmall (n : ℕ) (i : ι) (hi : ‖a i‖ < ‖b‖/4) :
      ‖evaluate (a i) (P n)‖ ≤ B * (9/16:ℝ)^n := by
    rw [show evaluate (a i) (P n) = evaluate (a i) H * (evaluate (a i) (dampingPolynomial b))^n by
      simp [P], norm_mul, norm_pow]
    exact mul_le_mul (hB (a i) (ha i))
      (pow_le_pow_left₀ (norm_nonneg _) (evaluate_damping_sharp hb hi.le) _) (by positivity) hB0
  have hpoint (n : ℕ) (i : ι) : spectralTerm (w i) (a i) (P n) ≤
      (if i = j then -w j else 0) + δ n * (w i * ‖a i‖^2) := by
    have hδ : 0 ≤ δ n * (w i * ‖a i‖^2) := mul_nonneg (sq_nonneg _) (mul_nonneg (hw0 i) (sq_nonneg _))
    by_cases hij : i = j
    · subst i
      simp only [spectralTerm, ← show b = a j from rfl, hP, I_sq, neg_re, one_re, mul_neg, mul_one,
        if_pos rfl]
      exact le_add_of_nonneg_right hδ
    simp only [if_neg hij, zero_add]
    by_cases hi : ‖a i‖ < ‖b‖/4
    · exact (le_abs_self _).trans (spectralTerm_bound (hw0 i) (hsmall n i hi))
    · by_cases hb₁ : a i = b
      · simp only [spectralTerm, hb₁, hP, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₁] using hδ)
      by_cases hb₂ : a i = conj b
      · simp only [spectralTerm, hb₂, hPc, neg_sq, I_sq, neg_re, one_re, mul_neg, mul_one]
        exact (neg_nonpos.mpr (hw0 i)).trans (by simpa [hb₂] using hδ)
      simp [spectralTerm, hzero n i (hcover i (le_of_not_gt hi) hb₁ hb₂), hδ]
  refine ⟨P n, fun h => I_ne_zero (by simpa [h] using (hP n).symm), hPdeg n, ?_⟩
  have hk : Summable (fun i : ι => if i = j then -w j else 0) := hasSum_ite_eq _ _ |>.summable
  calc
    _ ≤ ∑' i, ((if i = j then -w j else 0) + δ n * (w i * ‖a i‖^2)) :=
      Summable.tsum_le_tsum (hpoint n) (spectralTerm_summable hw0 ha hs _)
        (hk.add (hs.mul_left (δ n)))
    _ = -w j + δ n * (∑' i, w i * ‖a i‖^2) := by
      rw [hk.tsum_add (hs.mul_left (δ n)), tsum_ite_eq, Summable.tsum_mul_left _ hs]
    _ ≤ -w j + δ n * T :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hT (show 0 ≤ δ n from sq_nonneg _))

/-- A simple closed-form damping budget. The geometric bound is much sharper,
but the reciprocal linear estimate also gives a direct natural-ceiling bound. -/
private theorem damping_sq_times_nat (n : ℕ) :
    ((9/16:ℝ)^n)^2 * ((n:ℝ)+1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (81/256:ℝ)*((n:ℝ)+2) ≤ (n:ℝ)+1 := by
      linarith [show (0:ℝ) ≤ (n:ℝ) by positivity]
    calc
      _ = ((9/16:ℝ)^n)^2 * ((81/256:ℝ)*((n:ℝ)+2)) := by
        rw [pow_succ, Nat.cast_succ]
        ring
      _ ≤ ((9/16:ℝ)^n)^2 * ((n:ℝ)+1) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ 1 := ih

private def inverseRate (q : Upper) : ℂ := (divisorRate q)⁻¹

private theorem inverseRate_le_one (q : Upper) : ‖inverseRate q‖ ≤ 1 := by
  have h : 1 ≤ ‖divisorRate q‖ := (divisorRate_bounds q).1.trans
    ((le_abs_self _).trans (abs_re_le_norm _))
  rw [inverseRate, norm_inv, ← one_div, div_le_one (zero_lt_one.trans_le h)]
  exact h

private theorem inverseRate_ne_zero (q : Upper) : inverseRate q ≠ 0 := by
  have h : 0 < (divisorRate q).re := zero_lt_one.trans_le (divisorRate_bounds q).1
  refine inv_ne_zero (fun hz => ?_)
  rw [hz, zero_re] at h
  exact (lt_irrefl _ h)

private theorem divisorWeight_ge_one (q : Upper) : 1 ≤ divisorWeight q := by
  change (1:ℝ) ≤ (multiplicity q.1 : ℝ)
  exact_mod_cast Nat.succ_le_of_lt (mult_pos q.1)

private theorem xi_spectral_sum
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2)) :
    Summable (fun q : Upper => divisorWeight q * ‖inverseRate q‖^2) := by
  have h := hsum.subtype {q : Zero | 0 < q.1.im}
  refine Summable.of_nonneg_of_le
    (fun q => mul_nonneg (zero_le_one.trans (divisorWeight_ge_one q)) (sq_nonneg _)) ?_ h
  intro q
  change divisorWeight q * ‖inverseRate q‖^2 ≤ divisorWeight q / ‖q.1.1‖^2
  rw [div_eq_mul_inv, ← show ‖inverseRate q‖ = (‖q.1.1‖^2)⁻¹ by
    simp [inverseRate, divisorRate, norm_inv, norm_pow]]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (divisorWeight_ge_one q))
  simpa only [pow_two, one_mul] using
    mul_le_mul_of_nonneg_right (inverseRate_le_one q) (norm_nonneg (inverseRate q))

private theorem inverseRate_injective : Function.Injective inverseRate := by
  intro p q hpq
  have he : p.1.1^2 = q.1.1^2 := neg_injective (inv_injective hpq)
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h | h
  · exact Subtype.ext (Subtype.ext h)
  · have him := congrArg Complex.im h
    rw [neg_im] at him
    have hp : 0 < p.1.1.im := p.2
    have hq : 0 < q.1.1.im := q.2
    linarith

private theorem evaluate_coeffs (p : ℝ[X]) (z : ℂ) :
    complexPolynomial (fun i : Fin (p.natDegree+1) => p.coeff i) z = evaluate z p := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [complexPolynomial, map_sum, map_mul, map_pow, evaluate_C, evaluate_X]
  exact Fin.sum_univ_eq_sum_range (fun i => (p.coeff i : ℂ) * z^i) _

/-- The two separately integrated Appell energies for the actual xi heat trace. -/
def xiResidualEnergies (p : ℝ[X]) : ℝ × ℝ :=
  IntegratedFiveD4.integratedEnergies xiTheta (fun i : Fin (p.natDegree+1) => p.coeff i)

private theorem xiResidualEnergies_zero : xiResidualEnergies (0 : ℝ[X]) = 0 := by
  simp [xiResidualEnergies, IntegratedFiveD4.integratedEnergies, IntegratedFiveD4.weightedEnergiesAt,
    IntegratedFiveD4.assembledEnergies_eq, IntegratedFiveD4.appellCoordinates,
    FiveD4ActualZeta.assembleSignedRoots_eq, IntegratedFiveD4.rootEnergies, AppellContribution.appellImage]

private theorem energy_difference_spectrum
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2)) (p : ℝ[X]) :
    (xiResidualEnergies p).1 - (xiResidualEnergies p).2 =
      ∑' q : Upper, spectralTerm (divisorWeight q) (inverseRate q) p := by
  let c := fun i : Fin (p.natDegree+1) => p.coeff i
  have hi := IntegratedFiveD4.weightedEnergies_integrable xiTheta c (xiTheta_monomial_integrable hsum)
  change (IntegratedFiveD4.integratedEnergies xiTheta c).1 -
    (IntegratedFiveD4.integratedEnergies xiTheta c).2 = _
  rw [← IntegratedFiveD4.integratedDifference_eq_energy_difference xiTheta c hi.1 hi.2,
    xi_full_theta_spectral_form hsum]
  simp_rw [c, evaluate_coeffs, spectralTerm, inverseRate]

private theorem inverseRate_im_eq_zero_iff (q : Upper) :
    (inverseRate q).im = 0 ↔ q.1.1.re = 0 := by
  rw [inverseRate, spectral_transverse, _root_.div_eq_zero_iff]
  have hd : divisorRate q ≠ 0 := fun h => inverseRate_ne_zero q (by simp [inverseRate, h])
  have hn : normSq (divisorRate q) ≠ 0 := (normSq_pos.mpr hd).ne'
  have hy : q.1.1.im ≠ 0 := ne_of_gt q.2
  simp [hn, hy]

/-- An off-line zero yields an explicit geometrically damped polynomial family.
The estimate uses the total squared inverse-rate mass as a conservative tail bound. -/
theorem off_line_zero_quantitative_reversal
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) :
    ∃ (H : ℝ[X]) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ,
      let a := (divisorRate q)⁻¹
      let D : ℝ[X] := X * (C (2*a.re) - X) * C ((normSq a)⁻¹)
      let p := H * D^n
      p ≠ 0 ∧ (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤
        -divisorWeight q + (B * (9/16:ℝ)^n)^2 *
          (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) := by
  obtain ⟨H, B, hB, hP⟩ := quantitative_residual_of_nonreal_atom divisorWeight_ge_one
    inverseRate_le_one (xi_spectral_sum hsum) q
      (fun hi => hq ((inverseRate_im_eq_zero_iff q).mp hi))
  refine ⟨H, B, hB, ?_⟩
  intro n
  have hn := hP n
  dsimp only at hn ⊢
  rw [energy_difference_spectrum hsum]
  exact hn

/-- Explicit separation constant from the supplied finite zero window. -/
def xiWindowConstant (q : Upper) (s : Finset Upper) : ℝ :=
  let b := (divisorRate q)⁻¹
  let a (r : Upper) := (divisorRate r)⁻¹
  let u := I / (b * ∏ r ∈ s, (b-a r)*(b-conj (a r)))
  let k := u.im / b.im
  (4:ℝ)^s.card * (‖u.re-k*b.re‖+‖k‖)

/-- An explicit degree bound at each damping exponent, with all constants
specified by the finite competing-zero window and a certified spectral mass bound. -/
theorem off_line_zero_degree_reversal_bound
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) (s : Finset Upper)
    (hsep : ∀ r ∈ s, (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ ∧
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹))
    (hcover : ∀ r : Upper, ‖(divisorRate q)⁻¹‖/4 ≤ ‖(divisorRate r)⁻¹‖ →
      (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ →
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹) → r ∈ s)
    (T : ℝ) (hT : (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) ≤ T) (n : ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*n ∧
      (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤
        -divisorWeight q + (xiWindowConstant q s * (9/16:ℝ)^n)^2 * T := by
  obtain ⟨p, hp, hd, hQ⟩ := bounded_degree_residual_of_nonreal_atom divisorWeight_ge_one
    inverseRate_le_one (xi_spectral_sum hsum) q
      (fun hi => hq ((inverseRate_im_eq_zero_iff q).mp hi)) s hsep hcover T hT n
  refine ⟨p, hp, hd, ?_⟩
  rw [energy_difference_spectrum hsum]
  exact hQ

/-- A fully specified degree limit with a guaranteed energy reversal of at
least half the target multiplicity. No existential polynomial or tail constant
appears in the degree limit. -/
theorem off_line_zero_explicit_degree_witness
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) (s : Finset Upper)
    (hsep : ∀ r ∈ s, (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ ∧
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹))
    (hcover : ∀ r : Upper, ‖(divisorRate q)⁻¹‖/4 ≤ ‖(divisorRate r)⁻¹‖ →
      (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ →
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹) → r ∈ s)
    (T : ℝ) (hT : (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) ≤ T) :
    let N := Nat.ceil (2 * (xiWindowConstant q s)^2 * T / divisorWeight q)
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*N ∧
      (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤ -divisorWeight q / 2 := by
  let B := xiWindowConstant q s
  let N := Nat.ceil (2*B^2*T / divisorWeight q)
  change ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*N ∧
    (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤ -divisorWeight q/2
  have hm : 0 < divisorWeight q := zero_lt_one.trans_le (divisorWeight_ge_one q)
  have hc : 2*B^2*T / divisorWeight q ≤ (N:ℝ) := Nat.le_ceil _
  have hcc := (div_le_iff₀ hm).mp hc
  have hmass : B^2*T ≤ divisorWeight q/2 * ((N:ℝ)+1) := by
    nlinarith only [hcc, hm]
  have htail : (B*(9/16:ℝ)^N)^2*T ≤ divisorWeight q/2 := by
    calc
      _ = ((9/16:ℝ)^N)^2*(B^2*T) := by ring
      _ ≤ ((9/16:ℝ)^N)^2*(divisorWeight q/2*((N:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
      _ = (divisorWeight q/2)*(((9/16:ℝ)^N)^2*((N:ℝ)+1)) := by ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left (damping_sq_times_nat N)
          (show 0 ≤ divisorWeight q/2 by positivity)
  obtain ⟨p, hp, hd, hQ⟩ := off_line_zero_degree_reversal_bound hsum q hq s hsep hcover T hT N
  change (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤
    -divisorWeight q + (B*(9/16:ℝ)^N)^2*T at hQ
  exact ⟨p, hp, hd, by linarith⟩

/-- A hypothetical off-line zero yields a nonzero polynomial favoring the opposite energy.
All terms from the actual inverse zero spectrum and all theta scales enter the comparison. -/
theorem off_line_zero_yields_reversed_energy_order
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ (xiResidualEnergies p).1 < (xiResidualEnergies p).2 := by
  obtain ⟨p,hp,hneg⟩ := negative_residual_of_nonreal_atom divisorWeight_ge_one inverseRate_le_one
    (xi_spectral_sum hsum) q (fun hi => hq ((inverseRate_im_eq_zero_iff q).mp hi))
  exact ⟨p, hp, sub_neg.mp ((energy_difference_spectrum hsum p).trans_lt hneg)⟩

/-- Even weak dominance on every nonzero residual forces the critical-line conclusion. -/
theorem all_residual_weak_order_implies_RH
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (h : ∀ p : ℝ[X], p ≠ 0 → (xiResidualEnergies p).2 ≤ (xiResidualEnergies p).1) :
    RiemannHypothesis := by
  apply Current.xi_confinement_iff_RH.mp
  have hupper (q : Upper) : q.1.1.re = 0 := by
    by_contra hq
    obtain ⟨p,hp,hneg⟩ := off_line_zero_yields_reversed_energy_order hsum q hq
    exact (not_lt_of_ge (h p hp)) hneg
  intro z hz
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hp : 0 < (-z).im := by simpa using hneg
    have hr := hupper ⟨⟨-z, (Current.xi_even _).trans hz⟩, hp⟩
    simpa using hr
  · have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hzero.symm)
    exact (XiReflection.centeredXi_real_ne_zero _ (by rwa [he])).elim
  · exact hupper ⟨⟨z,hz⟩,hpos⟩

private theorem spectralTerm_real {w : ℝ} {b : ℂ} (hb : b.im = 0) (p : ℝ[X]) :
    spectralTerm w b p = w * (b.re * p.eval b.re)^2 := by
  have he : b = b.re := Complex.ext (by simp) (by simpa using hb)
  rw [he]
  simp only [spectralTerm, evaluate_ofReal, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_pow]

/-- Under critical-line confinement, the complete form is a strictly positive weighted square.
Infinitude of the upper zero divisor ensures a nonzero polynomial misses at least one node. -/
theorem RH_implies_all_residual_strict_order [Infinite Upper]
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (hRH : RiemannHypothesis) (p : ℝ[X]) (hp : p ≠ 0) :
    (xiResidualEnergies p).2 < (xiResidualEnergies p).1 := by
  have hreal (q : Upper) : (inverseRate q).im = 0 :=
    (inverseRate_im_eq_zero_iff q).mpr (Current.xi_confinement_iff_RH.mpr hRH _ q.1.2)
  have hw (q : Upper) : 0 < divisorWeight q := zero_lt_one.trans_le (divisorWeight_ge_one q)
  have hterm (q : Upper) : 0 ≤ spectralTerm (divisorWeight q) (inverseRate q) p := by
    rw [spectralTerm_real (hreal q)]
    exact mul_nonneg (hw q).le (sq_nonneg _)
  have hex : ∃ q : Upper, evaluate (inverseRate q) p ≠ 0 := by
    by_contra! hall
    apply Set.infinite_range_of_injective inverseRate_injective
    apply (p.rootSet_finite ℂ).subset
    rintro z ⟨q, rfl⟩
    exact mem_rootSet.mpr ⟨hp, hall q⟩
  obtain ⟨q,hq⟩ := hex
  have hr0 : (inverseRate q).re ≠ 0 := fun h => inverseRate_ne_zero q (Complex.ext (by simpa using h)
    (by simpa using hreal q))
  have he : inverseRate q = (inverseRate q).re := Complex.ext (by simp) (by simpa using hreal q)
  have hp0 : p.eval (inverseRate q).re ≠ 0 := by
    rw [he] at hq
    exact fun h => hq (by simp [evaluate_ofReal, h])
  have hpos : 0 < spectralTerm (divisorWeight q) (inverseRate q) p := by
    rw [spectralTerm_real (hreal q)]
    exact mul_pos (hw q) (sq_pos_of_ne_zero (mul_ne_zero hr0 hp0))
  apply sub_pos.mp
  rw [energy_difference_spectrum hsum p]
  exact (spectralTerm_summable (fun i => (hw i).le) inverseRate_le_one (xi_spectral_sum hsum) p).tsum_pos
    hterm q hpos

theorem all_residual_strict_order_iff_RH [Infinite Upper]
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2)) :
    (∀ p : ℝ[X], p ≠ 0 → (xiResidualEnergies p).2 < (xiResidualEnergies p).1) ↔ RiemannHypothesis :=
  ⟨fun h => all_residual_weak_order_implies_RH hsum (fun p hp => (h p hp).le),
    RH_implies_all_residual_strict_order hsum⟩

/-- Complexification adds the two real-coordinate energy magnitudes for each phase. -/
theorem RH_implies_strict_order_for_complex_coordinates [Infinite Upper]
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (hRH : RiemannHypothesis) (u v : ℝ[X]) (h : u ≠ 0 ∨ v ≠ 0) :
    (xiResidualEnergies u).2 + (xiResidualEnergies v).2 <
      (xiResidualEnergies u).1 + (xiResidualEnergies v).1 := by
  have H := RH_implies_all_residual_strict_order hsum hRH
  have hle (p : ℝ[X]) : (xiResidualEnergies p).2 ≤ (xiResidualEnergies p).1 := by
    by_cases hp : p = 0
    · simp [hp, xiResidualEnergies_zero]
    · exact (H p hp).le
  rcases h with hu | hv
  · exact add_lt_add_of_lt_of_le (H u hu) (hle v)
  · exact add_lt_add_of_le_of_lt (hle u) (H v hv)

#print axioms Wells.ThetaResidualCriterion.off_line_zero_degree_reversal_bound
#print axioms Wells.ThetaResidualCriterion.off_line_zero_explicit_degree_witness
#print axioms Wells.ThetaResidualCriterion.off_line_zero_quantitative_reversal
#print axioms Wells.ThetaResidualCriterion.off_line_zero_yields_reversed_energy_order
#print axioms Wells.ThetaResidualCriterion.all_residual_weak_order_implies_RH
#print axioms Wells.ThetaResidualCriterion.RH_implies_all_residual_strict_order
#print axioms Wells.ThetaResidualCriterion.all_residual_strict_order_iff_RH
#print axioms Wells.ThetaResidualCriterion.RH_implies_strict_order_for_complex_coordinates

end Wells.ThetaResidualCriterion
