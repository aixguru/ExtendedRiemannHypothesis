module

public import Mathlib
public import Theorem6_IntegratedFiveD4
public import Theorem6_XiHadamard

@[expose] public section

/-! Exact full-range integrals for the zero-divisor heat trace in the Appell form. -/

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Nat Topology

noncomputable section
namespace Wells.ThetaSpectrum

private def heatMonomial (r : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^n * exp (-r * x)

private theorem heatMonomial_norm (r : ℂ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖heatMonomial r n x‖ = x^n * Real.exp (-(r.re*x)) := by
  simp [heatMonomial, Complex.norm_exp, Complex.mul_re, abs_of_nonneg hx]

private theorem heatMonomial_integrable {r : ℂ} (hr : 0 < r.re) (n : ℕ) :
    IntegrableOn (heatMonomial r n) (Ioi 0) := by
  have hc : Continuous (heatMonomial r n) := by unfold heatMonomial; fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := r.re)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hr
  rw [IntegrableOn] at h
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul] at h
  exact h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
    (heatMonomial_norm r n hx.le).symm)

private theorem heatMonomial_norm_integral {r : ℂ} (hr : 0 < r.re) (n : ℕ) :
    (∫ x in Ioi 0, ‖heatMonomial r n x‖) = (1/r.re)^(n+1) * (n !:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hr
  have hp : (1/r.re)^((n:ℝ)+1) = (1/r.re)^(n+1:ℕ) := by
    rw [← Nat.cast_succ, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => heatMonomial_norm r n hx.le)]
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, hp] using h

private theorem heatMonomial_decay {r : ℂ} (hr : 0 < r.re) (n : ℕ) :
    Tendsto (heatMonomial r n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n r.re hr
  simp only [Real.rpow_natCast, neg_mul] at h ⊢
  exact h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun x hx =>
    by simpa only [neg_mul] using (heatMonomial_norm r n hx).symm))

private theorem heatMonomial_deriv (r : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (heatMonomial r (n+1))
      (((n:ℂ)+1) * heatMonomial r n x - r * heatMonomial r (n+1) x) x := by
  have hx := hasDerivAt_id (x : ℂ)
  have hd := (hx.pow (n+1)).mul ((hx.const_mul (-r)).cexp)
  have h := hd.comp_ofReal
  change HasDerivAt (heatMonomial r (n+1)) _ x at h
  convert h using 1
  simp only [heatMonomial, Nat.cast_succ, add_tsub_cancel_right, mul_one, Pi.pow_apply, id_eq]
  ring

/-- The exact Laplace integral for a complex rate in the open right half-plane. -/
private theorem heatMonomial_integral {r : ℂ} (hr : 0 < r.re) (n : ℕ) :
    (∫ x in Ioi 0, heatMonomial r n x) = (n !:ℂ) * r⁻¹^(n+1) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -r) (by simpa using hr) 0
    simpa [heatMonomial, div_eq_mul_inv] using h
  | succ n ih =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := 0) (fun x _ => heatMonomial_deriv r n x)
      (((heatMonomial_integrable hr n).const_mul ((n:ℂ)+1)).sub
        ((heatMonomial_integrable hr (n+1)).const_mul r))
      (heatMonomial_decay hr (n+1))
    rw [integral_sub ((heatMonomial_integrable hr n).const_mul ((n:ℂ)+1))
        ((heatMonomial_integrable hr (n+1)).const_mul r), integral_const_mul,
      integral_const_mul, ih] at h
    have hzero : heatMonomial r (n+1) 0 = 0 := by simp [heatMonomial]
    rw [hzero, sub_zero] at h
    apply (mul_right_inj' hr0).mp
    rw [← sub_eq_zero.mp h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show n.succ + 1 = n + 1 + 1 by omega, pow_succ]
    calc
      ((n : ℂ) + 1) * ((n !:ℂ) * r⁻¹ ^ (n + 1)) =
          ((n + 1) * (n !:ℂ) * r⁻¹ ^ (n + 1)) * (r * r⁻¹) := by
        rw [mul_inv_cancel₀ hr0, mul_one]; ring
      _ = _ := by ring

/-- The real heat trace uses the divisor multiplicities and the full complex rates. -/
def heatTrace {ι : Type*} (w : ι → ℝ) (r : ι → ℂ) (x : ℝ) : ℝ :=
  ∑' i, w i * (exp (-r i * x)).re

private theorem summable_heatTrace {ι : Type*} {w : ι → ℝ} {r : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 < (r i).re)
    (hsum : Summable (fun i => w i / (r i).re)) {x : ℝ} (hx : 0 < x) :
    Summable (fun i => w i * (exp (-r i * x)).re) := by
  refine Summable.of_norm_bounded (hsum.div_const x) (fun i => ?_)
  have hb : (r i).re*x ≤ Real.exp ((r i).re*x) := by
    linarith [Real.add_one_le_exp ((r i).re*x)]
  calc
    ‖w i * (exp (-r i * x)).re‖ ≤ w i * ‖exp (-r i * x)‖ := by
      rw [norm_mul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (hw i)
    _ = w i / Real.exp ((r i).re*x) := by
      simp [Complex.norm_exp, Complex.mul_re, Real.exp_neg, div_eq_mul_inv]
    _ ≤ w i / (r i).re / x := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (hw i) (mul_pos (hr i) hx) hb

private theorem trace_monomial {ι : Type*} [Countable ι] {w : ι → ℝ} {r : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 1 ≤ (r i).re)
    (hsum : Summable (fun i => w i / (r i).re)) (n : ℕ) :
    IntegrableOn (fun x => x^n * heatTrace w r x) (Ioi 0) ∧
      (∫ x in Ioi 0, x^n * heatTrace w r x) =
        ∑' i, (n !:ℝ) * w i * ((r i)⁻¹ ^ (n+1)).re := by
  let f (i : ι) (x : ℝ) := w i * (heatMonomial (r i) n x).re
  have hp (i : ι) : 0 < (r i).re := zero_lt_one.trans_le (hr i)
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) :=
    ((heatMonomial_integrable (hp i) n).re).const_mul _
  have hbound (i : ι) :
      (∫ x in Ioi 0, ‖f i x‖) ≤ (n !:ℝ) * (w i / (r i).re) := by
    calc
      (∫ x in Ioi 0, ‖f i x‖) ≤ ∫ x in Ioi 0, w i * ‖heatMonomial (r i) n x‖ := by
        apply integral_mono (hi i).norm ((heatMonomial_integrable (hp i) n).norm.const_mul _)
        intro x
        change ‖w i * (heatMonomial (r i) n x).re‖ ≤ w i * ‖heatMonomial (r i) n x‖
        rw [norm_mul, Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (hw i)
      _ = w i * ((1/(r i).re)^(n+1) * (n !:ℝ)) := by
        rw [integral_const_mul, heatMonomial_norm_integral (hp i)]
      _ ≤ _ := by
        rw [pow_succ', div_eq_mul_inv (w i), ← mul_assoc, mul_comm (n !:ℝ)]
        have hb : (1 / (r i).re)^n ≤ 1 :=
          pow_le_one₀ (one_div_nonneg.mpr (hp i).le) ((div_le_one (hp i)).mpr (hr i))
        have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
          (Nat.cast_nonneg (n !))) (mul_nonneg (hw i) (one_div_nonneg.mpr (hp i).le))
        convert ht using 1 <;> ring
  have hnorm : Summable (fun i => ∫ x in Ioi 0, ‖f i x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hbound (hsum.mul_left (n !:ℝ))
  have hterm (i : ι) (x : ℝ) : f i x = x^n * (w i * (exp (-r i * x)).re) := by
    simp [f, heatMonomial, Complex.mul_re, ← Complex.ofReal_pow]
    ring
  have hs (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : Summable (fun i => ‖f i x‖) := by
    have hs0 := (summable_heatTrace hw hp hsum hx).norm.mul_left ‖x^n‖
    refine hs0.congr fun i => ?_
    simp only [hterm, norm_mul]
  have heq : (fun x => x^n * heatTrace w r x) =ᵐ[volume.restrict (Ioi 0)] fun x => ∑' i, f i x := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    change x^n * heatTrace w r x = ∑' i, f i x
    simp_rw [heatTrace, hterm]
    exact (Summable.tsum_mul_left _ (summable_heatTrace hw hp hsum hx)).symm
  constructor
  · refine Integrable.congr ?_ heq.symm
    constructor
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
        (fun s => s.aestronglyMeasurable_sum fun i _ => (hi i).aestronglyMeasurable) ?_
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro x hx
      have h : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i x) atTop (𝓝 (∑' i, f i x)) :=
        (hs x hx).of_norm.hasSum
      simpa only [Finset.sum_apply] using h
    · rw [hasFiniteIntegral_iff_enorm]
      calc
        (∫⁻ x in Ioi 0, ‖∑' i, f i x‖ₑ) ≤ ∫⁻ x in Ioi 0, ∑' i, ‖f i x‖ₑ := by
          apply lintegral_mono_ae
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
            have hn : Summable (fun i => ‖f i x‖₊) := NNReal.summable_coe.mp (hs x hx)
            simp only [enorm_eq_nnnorm]
            rw [← ENNReal.coe_tsum hn, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
              coe_nnnorm, NNReal.coe_tsum]
            exact norm_tsum_le_tsum_norm (hs x hx)
        _ < ∞ := by
          rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
          have hco := fun i => ofReal_integral_norm_eq_lintegral_enorm (hi i)
          simp_rw [← hco]
          let a (i : ι) : NNReal := ⟨∫ x in Ioi 0, ‖f i x‖, integral_nonneg fun _ => norm_nonneg _⟩
          have ha : Summable a := NNReal.summable_coe.mp hnorm
          change (∑' i, ENNReal.ofReal (a i : ℝ)) < ⊤
          simp only [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_tsum ha, ENNReal.coe_lt_top]
  · rw [integral_congr_ae heq, ← integral_tsum_of_summable_integral_norm hi hnorm]
    congr 1
    funext i
    change (∫ x in Ioi 0, w i * (heatMonomial (r i) n x).re) = _
    rw [integral_const_mul]
    change w i * (∫ x in Ioi 0, RCLike.re (heatMonomial (r i) n x)) = _
    rw [integral_re (heatMonomial_integrable (hp i) n), heatMonomial_integral (hp i)]
    simp [Complex.mul_re]
    ring

private theorem spectrumPower_summable {ι : Type*} {w : ι → ℝ} {r : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 1 ≤ (r i).re)
    (hsum : Summable (fun i => w i / (r i).re)) (n : ℕ) :
    Summable (fun i => w i * ((r i)⁻¹^(n+1)).re) := by
  refine Summable.of_norm_bounded hsum fun i => ?_
  have hp : 0 < (r i).re := zero_lt_one.trans_le (hr i)
  have hnorm : (r i).re ≤ ‖r i‖ := le_trans (le_abs_self _) (abs_re_le_norm _)
  have hi : ‖(r i)⁻¹‖ ≤ 1 / (r i).re := by
    rw [norm_inv, one_div]
    exact inv_anti₀ hp hnorm
  have hi1 : ‖(r i)⁻¹‖ ≤ 1 := hi.trans ((div_le_one hp).mpr (hr i))
  rw [norm_mul, Real.norm_of_nonneg (hw i), div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left ?_ (hw i)
  calc
    ‖((r i)⁻¹^(n+1)).re‖ ≤ ‖(r i)⁻¹^(n+1)‖ := abs_re_le_norm _
    _ = ‖(r i)⁻¹‖^n * ‖(r i)⁻¹‖ := by rw [norm_pow, pow_succ]
    _ ≤ 1 * ‖(r i)⁻¹‖ := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (norm_nonneg _) hi1) (norm_nonneg _)
    _ ≤ 1 / (r i).re := by simpa only [one_mul] using hi

private theorem trace_moment {ι : Type*} [Countable ι] {w : ι → ℝ} {r : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 1 ≤ (r i).re)
    (hsum : Summable (fun i => w i / (r i).re)) (n : ℕ) :
    AppellContribution.moment (heatTrace w r) n = ∑' i, w i * ((r i)⁻¹^(n+1)).re := by
  rw [AppellContribution.moment, (trace_monomial hw hr hsum n).2]
  simp_rw [mul_assoc, Summable.tsum_mul_left _ (spectrumPower_summable hw hr hsum n)]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Evaluation of the real-coefficient polynomial on the complex spectrum. -/
def complexPolynomial {N : ℕ} (c : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * z^i.val

private theorem expand_spectral_square {N : ℕ} (c : Fin N → ℝ) (a : ℂ) (w : ℝ) :
    w * ((a * complexPolynomial c a)^2).re =
      ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (w * (a^(i.val+j.val+2)).re) := by
  simp only [complexPolynomial, Finset.mul_sum, pow_two (∑ i : Fin N, a * (↑(c i) * a^i.val)),
    Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : a * (↑(c i) * a^i.val) * (a * (↑(c j) * a^j.val)) =
      (↑(c i * c j) : ℂ) * a^(i.val+j.val+2) := by
    rw [Complex.ofReal_mul, pow_add a (i.val+j.val) 2, pow_add a i.val j.val, pow_two a]
    ring
  rw [mul_comm (a * (↑(c j) * a^j.val)), he, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- All theta scales and all spectral terms give the signed spectral square of the polynomial. -/
theorem integrated_spectral_form {ι : Type*} [Countable ι] {w : ι → ℝ} {r : ι → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 1 ≤ (r i).re)
    (hsum : Summable (fun i => w i / (r i).re)) {N : ℕ} (c : Fin N → ℝ) :
    IntegratedFiveD4.integratedDifference (heatTrace w r) c =
      ∑' k, w k * (((r k)⁻¹ * complexPolynomial c (r k)⁻¹)^2).re := by
  let n (i j : Fin N) := i.val+j.val+1
  let f (i j : Fin N) (x : ℝ) := (c i * c j / ((n i j) !:ℝ)) * (x^(n i j) * heatTrace w r x)
  let g (i j : Fin N) (k : ι) := (c i * c j) * (w k * ((r k)⁻¹^(n i j+1)).re)
  have hf (i j : Fin N) : IntegrableOn (f i j) (Ioi 0) :=
    ((trace_monomial hw hr hsum (n i j)).1).const_mul _
  have hg (i j : Fin N) : Summable (g i j) :=
    (spectrumPower_summable hw hr hsum (n i j)).mul_left _
  have he : (fun x => heatTrace w r x * AppellContribution.reflectedProfile c x) =
      fun x => ∑ i : Fin N, ∑ j : Fin N, f i j x := by
    funext x
    simp only [AppellContribution.reflectedProfile, Finset.mul_sum, f, n]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hj (i j : Fin N) : (∫ x in Ioi 0, f i j x) = ∑' k, g i j k := by
    change (∫ x in Ioi 0, (c i * c j / ((n i j) !:ℝ)) * (x^(n i j) * heatTrace w r x)) = _
    rw [integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
    change c i * c j * AppellContribution.moment (heatTrace w r) (n i j) = _
    exact (congrArg (fun a => c i * c j * a) (trace_moment hw hr hsum (n i j))).trans
      (Summable.tsum_mul_left _ (spectrumPower_summable hw hr hsum _)).symm
  rw [IntegratedFiveD4.integratedDifference_eq, he,
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hf i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hf _ j), hj, expand_spectral_square]
  change (∑ i : Fin N, ∑ j : Fin N, ∑' k, g i j k) = ∑' k, ∑ i : Fin N, ∑ j : Fin N, g i j k
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hg i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact (Summable.tsum_finsetSum (fun j _ => hg i j)).symm

open XiHadamard

def divisorRate (p : Upper) : ℂ := -(p.1.1^2)

def divisorWeight (p : Upper) : ℝ := multiplicity p.1

/-- The manuscript's theta heat trace, indexed by actual positive-height xi zeros. -/
def xiTheta : ℝ → ℝ := heatTrace divisorWeight divisorRate

theorem divisorRate_bounds (p : Upper) :
    1 ≤ (divisorRate p).re ∧ ‖p.1.1‖^2 ≤ 2 * (divisorRate p).re := by
  let q := p.1.1
  have hright := Current.xi_right_bound q p.1.2
  have hleft := Current.xi_right_bound (-q) ((Current.xi_even _).trans p.1.2)
  rw [neg_re] at hleft
  have hstrip : (1/2+q : ℂ).re ∈ Icc 0 1 := by
    simp [mem_Icc, add_re, div_ofNat_re]; constructor <;> linarith
  have hheight : 6 < q.im := by
    by_contra! h
    apply XiReflection.xi_ne_zero_of_height_six (1/2+q) hstrip _ p.1.2
    have hq : 0 < q.im := p.2
    simpa [add_im, div_ofNat_im, abs_of_pos hq] using h
  have hqre : q.re^2 < (1/2:ℝ)^2 := by
    apply sq_lt_sq' <;> linarith
  have hqim : (6:ℝ)^2 < q.im^2 := by
    apply sq_lt_sq' <;> linarith
  have hn := sq_norm_sub_sq_im q
  change 1 ≤ (-(q^2)).re ∧ ‖q‖^2 ≤ 2 * (-(q^2)).re
  simp only [neg_re, pow_two q, Complex.mul_re]
  constructor <;> nlinarith only [hqre, hqim, hn]

private theorem xiTheta_inputs
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2)) :
    Countable Upper ∧ Summable (fun p : Upper => divisorWeight p / (divisorRate p).re) := by
  have hw (p : Upper) : 0 < divisorWeight p := Nat.cast_pos.mpr (mult_pos p.1)
  have hp (p : Upper) : 0 < (divisorRate p).re := zero_lt_one.trans_le (divisorRate_bounds p).1
  have hnorm (p : Upper) : 0 < ‖p.1.1‖^2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h => ?_)
    have hn := p.2
    rw [h, zero_im] at hn
    exact (lt_irrefl _ hn)
  have hs := hsum.subtype {p : Zero | 0 < p.1.im}
  change Summable (fun p : Upper => divisorWeight p / ‖p.1.1‖^2) at hs
  have hc : Function.support (fun p : Upper => divisorWeight p / ‖p.1.1‖^2) = univ := by
    ext p
    exact iff_of_true (div_pos (hw p) (hnorm p)).ne' (mem_univ _)
  have hr : Summable (fun p => divisorWeight p / (divisorRate p).re) := by
    refine Summable.of_nonneg_of_le (fun p => (div_pos (hw p) (hp p)).le) ?_ (hs.mul_left 2)
    intro p
    rw [← mul_div_assoc, div_le_div_iff₀ (hp p) (hnorm p)]
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left (divisorRate_bounds p).2 (hw p).le
  exact ⟨countable_univ_iff.mp (hc ▸ hs.countable_support), hr⟩

theorem xiTheta_monomial_integrable
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2)) (n : ℕ) :
    IntegrableOn (fun x => x^n * xiTheta x) (Ioi 0) := by
  obtain ⟨hcount, hs⟩ := xiTheta_inputs hsum
  letI : Countable Upper := hcount
  have hw (p : Upper) : 0 ≤ divisorWeight p := Nat.cast_nonneg _
  exact (trace_monomial hw (fun p => (divisorRate_bounds p).1) hs n).1

/-- The heat trace and the resolvent of the actual squared zero divisor agree on positive scales. -/
theorem xiTheta_laplace_transform
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioi 0, Real.exp (-(s*x)) * xiTheta x) =
      ∑' p : Upper, divisorWeight p * ((divisorRate p + (s:ℂ))⁻¹).re := by
  obtain ⟨hcount, hsum0⟩ := xiTheta_inputs hsum
  letI : Countable Upper := hcount
  let r (p : Upper) := divisorRate p + (s:ℂ)
  have hw (p : Upper) : 0 ≤ divisorWeight p := Nat.cast_nonneg _
  have hr0 (p : Upper) : 0 < (divisorRate p).re := zero_lt_one.trans_le (divisorRate_bounds p).1
  have hle (p : Upper) : (divisorRate p).re ≤ (r p).re := by simp [r, hs]
  have hr (p : Upper) : 1 ≤ (r p).re := (divisorRate_bounds p).1.trans (hle p)
  have hsum1 : Summable (fun p => divisorWeight p / (r p).re) :=
    Summable.of_nonneg_of_le (fun p => div_nonneg (hw p) ((hr0 p).le.trans (hle p)))
      (fun p => div_le_div_of_nonneg_left (hw p) (hr0 p) (hle p)) hsum0
  have h (x : ℝ) (hx : x ∈ Ioi 0) :
      Real.exp (-(s*x)) * xiTheta x = heatTrace divisorWeight r x := by
    simp only [xiTheta, heatTrace]
    rw [← Summable.tsum_mul_left _ (summable_heatTrace hw hr0 hsum0 hx)]
    congr 1
    funext p
    rw [show -r p * (x:ℂ) = -divisorRate p * x + ↑(-(s*x)) by simp [r]; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi h)]
  simpa [r] using (trace_monomial hw hr hsum1 0).2

/-- The full theta formula for actual xi. The input is classical divisor summability. -/
theorem xi_full_theta_spectral_form
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    {N : ℕ} (c : Fin N → ℝ) : IntegratedFiveD4.integratedDifference xiTheta c =
      ∑' p : Upper, divisorWeight p * (((divisorRate p)⁻¹ * complexPolynomial c (divisorRate p)⁻¹)^2).re := by
  obtain ⟨hcount, hs⟩ := xiTheta_inputs hsum
  letI : Countable Upper := hcount
  have hw (p : Upper) : 0 ≤ divisorWeight p := Nat.cast_nonneg _
  exact integrated_spectral_form hw (fun p => (divisorRate_bounds p).1) hs c

private theorem analytic_conjugate {g : ℂ → ℂ} {q : ℂ} (hg : AnalyticAt ℂ g q) :
    AnalyticAt ℂ (fun z => conj (g (conj z))) (conj q) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have htq : Tendsto (fun z : ℂ => conj z) (𝓝 (conj q)) (𝓝 q) := by
    simpa only [conj_conj] using (continuous_conj.continuousAt (x := conj q)).tendsto
  filter_upwards [htq.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with z hz
  have ha := hz.hasDerivAt
  refine (show HasDerivAt (fun w => conj (g (conj w))) (conj (deriv g (conj z))) z
    from ?_).differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at ha ⊢
  have ht : Tendsto (fun w : ℂ => conj w) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (Set.mem_singleton_iff.mpr
      (by simpa only [conj_conj] using congrArg (starRingEnd ℂ) h))
  simpa only [Function.comp_def, map_div₀, map_sub, conj_conj] using
    (continuous_conj.continuousAt.tendsto.comp (ha.comp ht))

theorem centeredXi_reflect (q : ℂ) : Current.centeredXi (Wells.reflect q) =
    conj (Current.centeredXi q) := by
  rw [Wells.reflect, Current.xi_even, XiReflection.centeredXi_conj]

/-- Equation (31a) uses this same-height reflection of the actual zero divisor. -/
def mirror (p : Upper) : Upper :=
  ⟨⟨Wells.reflect p.1.1, by simp [centeredXi_reflect, p.1.2]⟩, by
    simpa [Wells.reflect] using p.2⟩

theorem mirror_weight (p : Upper) : divisorWeight (mirror p) = divisorWeight p := by
  have hm : multiplicity (mirror p).1 = multiplicity p.1 := by
    apply AnalyticAt.unique_eventuallyEq_pow_smul_nonzero (local_factor (mirror p).1)
    obtain ⟨g, ha, hn, hf⟩ := local_factor p.1
    let n := multiplicity p.1
    let G := fun z => (-1:ℂ)^n * conj (g (Wells.reflect z))
    have hG : AnalyticAt ℂ G (mirror p).1.1 := by
      have h := analytic_conjugate ha
      have h' : AnalyticAt ℂ (fun z => conj (g (conj z))) (-((mirror p).1.1)) := by
        simpa [mirror, Wells.reflect] using h
      exact analyticAt_const.mul (h'.comp analyticAt_id.neg)
    refine ⟨G, hG, ?_, ?_⟩
    · simp [G, mirror, Wells.reflect, hn]
    · have ht : Tendsto Wells.reflect (𝓝 (mirror p).1.1) (𝓝 p.1.1) := by
        have hc : Continuous Wells.reflect := continuous_conj.neg
        simpa [mirror, Wells.reflect] using (hc.continuousAt (x := (mirror p).1.1)).tendsto
      filter_upwards [ht.eventually hf] with z hz
      have hc := congrArg (fun u : ℂ => conj u) hz
      change conj (Current.centeredXi (Wells.reflect z)) = _ at hc
      rw [centeredXi_reflect, conj_conj] at hc
      simp only [smul_eq_mul, map_mul, map_pow, map_sub, Wells.reflect, map_neg, conj_conj] at hc
      rw [hc]
      change (-z - conj p.1.1)^n * conj (g (Wells.reflect z)) =
        (z - Wells.reflect p.1.1)^n * G z
      rw [show -z - conj p.1.1 = (z - Wells.reflect p.1.1)*(-1) by unfold Wells.reflect; ring,
        mul_pow, mul_assoc]
  exact congrArg (fun m : ℕ => (m:ℝ)) hm

theorem mirror_rate (p : Upper) : divisorRate (mirror p) = conj (divisorRate p) := by
  simp [divisorRate, mirror, Wells.reflect, map_pow, neg_sq]

theorem spectral_transverse (p : Upper) :
    (divisorRate p)⁻¹.im = 2 * p.1.1.re * p.1.1.im / normSq (divisorRate p) := by
  rw [Complex.inv_im]
  simp only [divisorRate, Complex.neg_im, neg_neg, Wells.square_imaginary_part]

private theorem polynomial_conj {N : ℕ} (c : Fin N → ℝ) (z : ℂ) :
    complexPolynomial c (conj z) = conj (complexPolynomial c z) := by
  simp [complexPolynomial, map_sum, map_mul, map_pow]

def spectralValue {N : ℕ} (c : Fin N → ℝ) (p : Upper) : ℂ :=
  (divisorRate p)⁻¹ * complexPolynomial c (divisorRate p)⁻¹

theorem mirror_pair_signed_squares {N : ℕ} (c : Fin N → ℝ) (p : Upper) :
    divisorWeight p * ((spectralValue c p)^2).re +
      divisorWeight (mirror p) * ((spectralValue c (mirror p))^2).re =
        2 * divisorWeight p * ((spectralValue c p).re^2 - (spectralValue c p).im^2) := by
  have he : spectralValue c (mirror p) = conj (spectralValue c p) := by
    have hinv : (conj (divisorRate p))⁻¹ = conj ((divisorRate p)⁻¹) :=
      (map_inv₀ (starRingEnd ℂ) (divisorRate p)).symm
    rw [spectralValue, spectralValue, mirror_rate, hinv, polynomial_conj, map_mul]
  rw [mirror_weight, he]
  simp only [pow_two, Complex.mul_re, conj_re, conj_im]
  ring

def conjugateRates (r : ℂ) (b : Bool) : ℂ := if b then r else conj r

def pairedTheta (r : ℂ) : ℝ → ℝ := heatTrace (fun _ => 1) (conjugateRates r)

private theorem pairedTheta_eq (r : ℂ) (x : ℝ) :
    pairedTheta r x = 2 * Real.exp (-(r.re * x)) * Real.cos (r.im * x) := by
  simp [pairedTheta, heatTrace, tsum_fintype, Fintype.sum_bool, conjugateRates,
    Complex.exp_re, Complex.mul_re, Complex.mul_im]
  ring

/-- The model used for the first Schur test has a sign-changing theta weight on positive scales. -/
theorem critical_strip_pair_density_changes_sign :
    let r : ℂ := -(((1/4 : ℂ) + 8*I)^2)
    pairedTheta r (Real.pi/4) < 0 ∧ 0 < pairedTheta r (Real.pi/2) := by
  let r : ℂ := -(((1/4 : ℂ) + 8*I)^2)
  have hi : r.im = -4 := by
    norm_num [r, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  change pairedTheta r (Real.pi/4) < 0 ∧ 0 < pairedTheta r (Real.pi/2)
  rw [pairedTheta_eq, pairedTheta_eq, hi,
    show (-4:ℝ) * (Real.pi/4) = -Real.pi by ring,
    show (-4:ℝ) * (Real.pi/2) = -(2*Real.pi) by ring,
    Real.cos_neg, Real.cos_neg, Real.cos_pi, Real.cos_two_pi]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num),
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) zero_lt_one⟩

private theorem pairedTheta_monomial {r : ℂ} (hr : 1 ≤ r.re) (n : ℕ) :
    IntegrableOn (fun x => x^n * pairedTheta r x) (Ioi 0) ∧
      AppellContribution.moment (pairedTheta r) n = 2 * (r⁻¹^(n+1)).re := by
  have hw : ∀ _ : Bool, (0:ℝ) ≤ 1 := fun _ => zero_le_one
  have hrate (b : Bool) : 1 ≤ (conjugateRates r b).re := by cases b <;> simpa [conjugateRates] using hr
  have hs : Summable (fun b : Bool => (1:ℝ)/(conjugateRates r b).re) := Summable.of_finite
  refine ⟨(trace_monomial hw hrate hs n).1, ?_⟩
  unfold pairedTheta
  rw [trace_moment hw hrate hs, tsum_fintype, Fintype.sum_bool]
  simp only [conjugateRates, if_pos rfl, Bool.false_eq_true, ↓reduceIte, one_mul,
    ← map_inv₀ (starRingEnd ℂ) r, ← map_pow, conj_re]
  ring

private theorem pair_first_determinant (a : ℂ) :
    (2 * (a^2).re) * (2 * (a^4).re) - (2 * (a^3).re)^2 =
      -4 * (normSq a)^2 * a.im^2 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, normSq_apply]
  ring

/-- The signed Schur comparison for the two-rate model can be strictly negative. -/
theorem reflected_pair_first_residual_negative {r : ℂ} (hr : 1 ≤ r.re)
    (hreal : 0 < (r⁻¹^2).re) (him : (r⁻¹).im ≠ 0) :
    let Θ := pairedTheta r
    let c := AppellContribution.moment Θ 2 / AppellContribution.moment Θ 1
    IntegratedFiveD4.integratedDifference Θ ![-c, 1] < 0 := by
  open AppellContribution in
  have mpos : 0 < moment (pairedTheta r) 1 := by
    rw [(pairedTheta_monomial hr 1).2]
    exact mul_pos (by norm_num) hreal
  dsimp only
  rw [IntegratedFiveD4.integratedDifference_linear]
  open AppellContribution in
  rw [first_residual_integrated _ mpos.ne'
    (by simpa only [pow_one] using (pairedTheta_monomial hr 1).1)
    (pairedTheta_monomial hr 2).1 (pairedTheta_monomial hr 3).1]
  open AppellContribution in
  rw [sub_div' mpos.ne']
  apply div_neg_of_neg_of_pos _ mpos
  rw [mul_comm, (pairedTheta_monomial hr 1).2, (pairedTheta_monomial hr 2).2,
    (pairedTheta_monomial hr 3).2, pair_first_determinant]
  have hnorm : 0 < normSq (r⁻¹) := normSq_pos.mpr fun h => him (by simp [h])
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hnorm))
    (sq_pos_of_ne_zero him)

/-- A reflected test divisor inside the centered strip. Its theta density changes sign. -/
theorem critical_strip_pair_fails_first_residual :
    let r : ℂ := -(((1/4 : ℂ) + 8*I)^2)
    let Θ := pairedTheta r
    let c := AppellContribution.moment Θ 2 / AppellContribution.moment Θ 1
    IntegratedFiveD4.integratedDifference Θ ![-c, 1] < 0 := by
  let r : ℂ := -(((1/4 : ℂ) + 8*I)^2)
  have hr : r.re = 1023/16 := by
    norm_num [r, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  have hi : r.im = -4 := by
    norm_num [r, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  apply reflected_pair_first_residual_negative (r := r)
  · rw [hr]; norm_num
  · norm_num [pow_two, Complex.mul_re, Complex.inv_re, Complex.inv_im, normSq_apply, hr, hi]
  · norm_num [Complex.inv_im, normSq_apply, hr, hi]

#print axioms Wells.ThetaSpectrum.integrated_spectral_form
#print axioms Wells.ThetaSpectrum.xiTheta_monomial_integrable
#print axioms Wells.ThetaSpectrum.xiTheta_laplace_transform
#print axioms Wells.ThetaSpectrum.xi_full_theta_spectral_form
#print axioms Wells.ThetaSpectrum.mirror_weight
#print axioms Wells.ThetaSpectrum.mirror_rate
#print axioms Wells.ThetaSpectrum.spectral_transverse
#print axioms Wells.ThetaSpectrum.mirror_pair_signed_squares
#print axioms Wells.ThetaSpectrum.reflected_pair_first_residual_negative
#print axioms Wells.ThetaSpectrum.critical_strip_pair_fails_first_residual
#print axioms Wells.ThetaSpectrum.critical_strip_pair_density_changes_sign

end Wells.ThetaSpectrum
