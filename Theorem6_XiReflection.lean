module

public import Mathlib
public import Theorem6_XiHadamard
public import Theorem6_Reflection

@[expose] public section

/-! # Classical analytic inputs for equation (31a) on the actual xi divisor -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
open Wells.Current

noncomputable section
namespace Wells.XiReflection

abbrev modifiedTheta := (HurwitzZeta.hurwitzEvenFEPair 0).f_modif

theorem kernel_upper {t : ℝ} (ht : 1 < t) :
    modifiedTheta t = ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
  simp [modifiedTheta, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, ht, ht.le]

theorem kernel_inv {t : ℝ} (ht : 0 < t) :
    modifiedTheta (1/t) = ↑(t^(1/2 : ℝ)) * modifiedTheta t := by
  have hg : (HurwitzZeta.hurwitzEvenFEPair 0).g_modif t = modifiedTheta t := by
    change (HurwitzZeta.hurwitzEvenFEPair 0).symm.f_modif t = _
    rw [HurwitzZeta.hurwitzEvenFEPair_zero_symm]
  have H := (HurwitzZeta.hurwitzEvenFEPair 0).hf_modif_FE t ht
  rw [hg] at H
  simpa [modifiedTheta, HurwitzZeta.hurwitzEvenFEPair] using H

private theorem kernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ (modifiedTheta t).re := by
  have upper (u : ℝ) (hu : 1 < u) : 0 ≤ (modifiedTheta u).re := by
    rw [kernel_upper hu, ofReal_re]
    have hs := HurwitzZeta.hasSum_int_evenKernel₀ 0 (zero_lt_one.trans hu)
    have h : 0 ≤ ∑' n : ℤ,
        if (n : ℝ) + 0 = 0 then 0 else Real.exp (-Real.pi * (n + (0:ℝ))^2 * u) :=
      tsum_nonneg fun n => by split_ifs <;> positivity
    rw [hs.tsum_eq] at h
    simpa using h
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hp : 1 < 1/t := (lt_div_iff₀ ht).mpr (by linarith)
    have H := upper _ hp
    rw [kernel_inv ht, re_ofReal_mul] at H
    exact nonneg_of_mul_nonneg_right H (Real.rpow_pos_of_pos ht _)
  · simp [modifiedTheta, WeakFEPair.f_modif]
  · exact upper _ h

private def M (s t : ℝ) : ℂ := (t : ℂ)^((s : ℂ)/2 - 1) * modifiedTheta t

private theorem mint (s : ℝ) : IntegrableOn (M s) (Ioi 0) := by
  have h := ((HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin
    ((s : ℂ) / 2)).1
  change IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) / 2 - 1) * modifiedTheta t) (Ioi 0)
  simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using h

private theorem mreal (s t : ℝ) (ht : 0 < t) :
    (M s t).re = t^(s/2-1) * (modifiedTheta t).re := by
  unfold M
  rw [← re_ofReal_mul, Complex.ofReal_cpow ht.le]
  push_cast
  rfl

private theorem mint_re (s : ℝ) :
    (∫ t in Ioi 0, (M s t).re) = 2 * (completedRiemannZeta₀ s).re := by
  simp_rw [← RCLike.re_to_complex]
  rw [integral_re (mint s)]
  change (mellin modifiedTheta ((s:ℂ)/2)).re = 2 * (mellin modifiedTheta ((s:ℂ)/2) / 2).re
  simp [div_ofNat_re]; ring

/-- Domination by the two Mellin transforms at -1 and 2 across the whole real strip. -/
theorem real_mellin_bound (s : ℝ) (hs : s ∈ Icc 0 1) :
    (completedRiemannZeta₀ s).re ≤ 2 * (completedRiemannZeta₀ 2).re := by
  have hmono : (∫ t in Ioi 0, (M s t).re) ≤
      ∫ t in Ioi 0, (M (-1) t).re + (M 2 t).re := by
    apply integral_mono_ae (mint s).re ((mint (-1)).re.add (mint 2).re)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change (M s t).re ≤ (M (-1) t).re + (M 2 t).re
    rw [mreal _ _ ht', mreal _ _ ht', mreal _ _ ht', ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ht')
    rcases le_total 1 t with h | h
    · apply le_add_of_nonneg_of_le (Real.rpow_nonneg ht'.le _)
      exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2])
    · apply le_add_of_le_of_nonneg _ (Real.rpow_nonneg ht'.le _)
      exact Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith [hs.1])
  have hi := integral_add (mint (-1)).re (mint 2).re
  simp only [RCLike.re_to_complex] at hi
  rw [hi, mint_re, mint_re, mint_re] at hmono
  have he := completedRiemannZeta₀_one_sub (2 : ℂ)
  norm_num at he hmono
  rw [he] at hmono
  linarith

/-- Positivity of the real part of xi throughout the closed real critical interval. -/
theorem xi_real_pos (s : ℝ) (hs : s ∈ Icc 0 1) : 0 < (xi s).re := by
  have hv := congrArg Complex.re Wells.XiHadamard.xi_two
  norm_num [xi, div_ofNat_re] at hv
  have hb := real_mellin_bound s hs
  have hu : (completedRiemannZeta₀ s).re < 1 := by linarith [Real.pi_lt_four]
  have hn : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hle : s*(1-s) ≤ 1 := by nlinarith [sq_nonneg (s - 1/2)]
  have hlt : s*(1-s)*(completedRiemannZeta₀ s).re < 1 := by
    by_cases hz : s*(1-s) = 0
    · simp [hz]
    · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left hu (lt_of_le_of_ne hn (Ne.symm hz))) hle
  simp [xi, div_ofNat_re, mul_re, mul_im]
  nlinarith

theorem centeredXi_real_ne_zero (x : ℝ) : centeredXi x ≠ 0 := by
  intro h
  have h1 := xi_right_bound x h
  have h2 := xi_right_bound (- (x:ℂ)) ((xi_even _).trans h)
  simp only [neg_re, ofReal_re] at h1 h2
  have hp := xi_real_pos (1/2 + x) ⟨by linarith, by linarith⟩
  have hh : xi (↑(1/2+x : ℝ)) = 0 := by push_cast; exact h
  rw [hh] at hp
  exact (lt_irrefl 0) hp

theorem kernel_conj (t : ℝ) (ht : 0 < t) : conj (modifiedTheta t) = modifiedTheta t := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · simp [modifiedTheta, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, ht, h, h.le]
  · simp [modifiedTheta, WeakFEPair.f_modif]
  · rw [kernel_upper h, conj_ofReal]

theorem regularized_conj (s : ℂ) : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  change mellin modifiedTheta (conj s / 2) / 2 = conj (mellin modifiedTheta (s / 2) / 2)
  rw [map_div₀, map_ofNat]
  congr 1
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : (t:ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (le_of_lt ht)]
    exact Real.pi_pos.ne
  have he : conj s / 2 - 1 = conj (s/2 - 1) := by simp [map_ofNat]
  simp only [smul_eq_mul, map_mul, he, cpow_conj _ _ hp, conj_ofReal, kernel_conj t ht]

theorem centeredXi_conj (q : ℂ) : centeredXi (conj q) = conj (centeredXi q) := by
  unfold centeredXi xi
  have he : (1/2 : ℂ) + conj q = conj (1/2 + q) := by simp [map_ofNat]
  rw [he, regularized_conj]
  simp [map_ofNat]

theorem finite_reps (T : ℝ) :
    {q : ℂ | centeredXi q = 0 ∧ 0 ≤ q.re ∧ 0 < q.im ∧ q.im ≤ T}.Finite := by
  let Z := {q : ℂ | centeredXi q = 0}
  have hZ : IsClosed Z ∧ IsDiscrete Z := by
    apply isClosed_and_discrete_iff.mpr
    intro p
    apply disjoint_principal_right.mpr
    apply (xi_analytic p (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    have hu := xi_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ p) h (mem_univ (1/2 : ℂ))
    norm_num [centeredXi, xi] at hu
  let B := Metric.closedBall (0 : ℂ) (1+T)
  have hb : IsCompact (B ∩ Z) := (isCompact_closedBall (0:ℂ) (1+T)).inter_right hZ.1
  have hd : IsDiscrete (B ∩ Z) := ⟨DiscreteTopology.of_subset hZ.2.to_subtype inter_subset_right⟩
  apply (hb.finite hd).subset
  intro q hq
  refine ⟨?_, hq.1⟩
  have hr := xi_right_bound q hq.1
  have hbnd := norm_le_abs_re_add_abs_im q
  rw [abs_of_nonneg hq.2.1, abs_of_pos hq.2.2.1] at hbnd
  change dist q 0 ≤ 1+T
  rw [dist_zero_right]
  linarith [hq.2.2.2]

/-- The representatives in equation (31a), taken from the actual analytic divisor. -/
def representatives (T : ℝ) : Finset ℂ := (finite_reps T).toFinset

theorem mem_representatives (q : ℂ) (T : ℝ) :
    q ∈ representatives T ↔ centeredXi q = 0 ∧ 0 ≤ q.re ∧ 0 < q.im ∧ q.im ≤ T :=
  Set.Finite.mem_toFinset _

/-- Equation (31a) detects every off-line zero through the specified height. -/
theorem xi_fixed_height (T : ℝ) (w : ℂ → ℝ) (hw : ∀ q ∈ representatives T, 0 < w q) :
    Wells.reflectionSum (representatives T) w = 0 ↔
      ∀ q : ℂ, centeredXi q = 0 → |q.im| ≤ T → q.re = 0 :=
  Wells.reflectionSum_eq_zero_iff_confinement_at_height centeredXi xi_even centeredXi_conj
    centeredXi_real_ne_zero T (representatives T) (fun q => mem_representatives q T) w hw

/-- All-height criterion for Mathlib's actual Riemann hypothesis, with unit weights. -/
theorem xi_reflection_iff_RH :
    (∀ T > 0, Wells.reflectionSum (representatives T) (fun _ => 1) = 0) ↔
      RiemannHypothesis :=
  (Wells.theorem6_one_iff_five centeredXi xi_even centeredXi_conj centeredXi_real_ne_zero
    representatives (fun t _ q => mem_representatives q t) _ (by intros; norm_num)).symm.trans
      xi_confinement_iff_RH

/-- Give each representative its analytic order of vanishing. -/
def weight (q : ℂ) : ℝ := if h : centeredXi q = 0 then
  (Wells.XiHadamard.multiplicity ⟨q,h⟩ : ℝ) else 0

private theorem weight_pos {T : ℝ} {q : ℂ} (hq : q ∈ representatives T) : 0 < weight q := by
  have hz := ((mem_representatives q T).mp hq).1
  simpa only [weight, dif_pos hz, Nat.cast_pos] using Wells.XiHadamard.mult_pos ⟨q,hz⟩

def energy (T : ℝ) := Wells.reflectionSum (representatives T) weight

private theorem reps_mono {S T : ℝ} (h : S ≤ T) : representatives S ⊆ representatives T := by
  intro q hq
  obtain ⟨hz,hx,hy,ht⟩ := (mem_representatives q S).mp hq
  exact (mem_representatives q T).mpr ⟨hz,hx,hy,ht.trans h⟩

/-- The change between heights is exactly the energy carried by newly included orbits. -/
theorem energy_increment (S T : ℝ) (h : S ≤ T) :
    energy T - energy S = Wells.reflectionSum (representatives T \ representatives S) weight := by
  unfold energy Wells.reflectionSum
  have hs := Finset.sum_sdiff (f := fun q : ℂ => weight q * (q^2).im^2) (reps_mono h)
  linarith

/-- Equation (31a) applied to the interval of ordinates (S,T]. -/
theorem energy_increment_formula (S T : ℝ) (h : S ≤ T) :
    energy T - energy S = 8 * ∑ q ∈ representatives T \ representatives S,
      weight q * q.re^2 * q.im^2 := by
  rw [energy_increment S T h, Wells.equation_31a]

theorem energy_mono : Monotone energy := by
  intro S T h
  apply sub_nonneg.mp
  rw [energy_increment_formula S T h]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro q hq
  exact mul_nonneg (mul_nonneg (weight_pos (Finset.mem_sdiff.mp hq).1).le (sq_nonneg _)) (sq_nonneg _)

theorem energy_zero : energy 0 = 0 := by
  have hh : representatives 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro q h
    obtain ⟨_,_,hy,hy0⟩ := (mem_representatives q 0).mp h
    linarith
  simp [energy, Wells.reflectionSum, hh]

/-- Theorem 6 as an exact gate at successive integer heights. -/
theorem zero_increments_iff_RH :
    (∀ n : ℕ, energy ((n : ℝ) + 1) - energy n = 0) ↔ RiemannHypothesis := by
  constructor
  · intro hg
    have he (n : ℕ) : energy n = 0 := by
      induction n with
      | zero => simpa using energy_zero
      | succ n ih => simpa [Nat.cast_succ, ih] using sub_eq_zero.mp (hg n)
    apply xi_confinement_iff_RH.mp
    intro q hq
    obtain ⟨n,hn⟩ := exists_nat_ge |q.im|
    exact (xi_fixed_height n weight (fun _ h => weight_pos h)).mp (he n) q hq hn
  · intro hr n
    have he (T : ℝ) : energy T = 0 :=
      (xi_fixed_height T weight (fun _ h => weight_pos h)).mpr
        (fun q hq _ => xi_confinement_iff_RH.mpr hr q hq)
    rw [he, he, sub_self]

/-- It suffices to prove an upper bound on each new height interval:
nonnegativity follows from the reflection equation itself. -/
theorem no_increase_iff_RH :
    (∀ n : ℕ, energy ((n : ℝ) + 1) ≤ energy n) ↔ RiemannHypothesis := by
  rw [← zero_increments_iff_RH]
  constructor
  · intro h n
    exact sub_eq_zero.mpr (le_antisymm (h n) (energy_mono (by linarith)))
  · intro h n
    exact (sub_eq_zero.mp (h n)).le

/-- A convex interpolation of the two reflected Mellin integrands bounds
the actual complex transform at every height in the closed critical strip. -/
theorem complex_mellin_bound (s : ℂ) (hs : s.re ∈ Icc 0 1) :
    ‖completedRiemannZeta₀ s‖ ≤ (Real.pi - 3)/6 := by
  let a : ℝ := (2-s.re)/3
  let b : ℝ := (1+s.re)/3
  have ha : 0 ≤ a := by dsimp [a]; linarith [hs.2]
  have hb : 0 ≤ b := by dsimp [b]; linarith [hs.1]
  have hab : a + b = 1 := by dsimp [a,b]; ring
  have hn (t : ℝ) (ht : 0 < t) : ‖modifiedTheta t‖ = (modifiedTheta t).re := by
    have him := congrArg Complex.im (kernel_conj t ht)
    simp only [conj_im] at him
    have he : modifiedTheta t = ((modifiedTheta t).re : ℂ) := Complex.ext rfl (by simp; linarith)
    conv_lhs => rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ht)]
  let f := fun t : ℝ => (t:ℂ)^(s/2-1) * modifiedTheta t
  have hbound : ‖∫ t in Ioi 0, f t‖ ≤
      ∫ t in Ioi 0, a*(M (-1) t).re + b*(M 2 t).re := by
    apply norm_integral_le_of_norm_le (((mint (-1)).re.const_mul a).add ((mint 2).re.const_mul b))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change ‖(t:ℂ)^(s/2-1)*modifiedTheta t‖ ≤ a*(M (-1) t).re + b*(M 2 t).re
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', hn t ht', mreal _ _ ht', mreal _ _ ht']
    simp only [sub_re, div_ofNat_re, one_re]
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ht')
    have hc := convexOn_exp.2 (mem_univ (Real.log t * ((-1:ℝ)/2-1)))
      (mem_univ (Real.log t * (2/2-1))) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [Real.rpow_def_of_pos ht', Real.rpow_def_of_pos ht', Real.rpow_def_of_pos ht']
    convert hc using 2
    dsimp [a,b]
    ring
  have hi := integral_add ((mint (-1)).re.const_mul a) ((mint 2).re.const_mul b)
  simp only [RCLike.re_to_complex, Pi.mul_apply] at hi
  rw [hi, integral_const_mul, integral_const_mul, mint_re, mint_re] at hbound
  have he := completedRiemannZeta₀_one_sub (2 : ℂ)
  norm_num at he hbound
  rw [he, ← add_mul, hab, one_mul] at hbound
  have hv := congrArg Complex.re Wells.XiHadamard.xi_two
  norm_num [xi, div_ofNat_re] at hv
  change ‖mellin modifiedTheta (s/2)‖ ≤ _ at hbound
  change ‖mellin modifiedTheta (s/2)/2‖ ≤ _
  rw [norm_div, norm_ofNat]
  linarith

/-- A zero requires a sufficiently large completed Mellin correction. -/
theorem necessary_at_zero {s : ℂ} (hs : s.re ∈ Icc 0 1) (hz : xi s = 0) :
    1 ≤ ‖s‖ * ‖s-1‖ * ((Real.pi-3)/6) := by
  have hzero : 1 + s*(s-1)*completedRiemannZeta₀ s = 0 := by simpa [xi] using hz
  have hone : s*(s-1)*completedRiemannZeta₀ s = -1 := by linear_combination hzero
  have hn := congrArg norm hone
  simp only [norm_mul, norm_neg, norm_one] at hn
  rw [← hn]
  exact mul_le_mul_of_nonneg_left (complex_mellin_bound s hs) (by positivity)

/-- The actual completed function has no zeros for |Im(s)| ≤ 6 in the closed strip. -/
theorem xi_ne_zero_of_height_six (s : ℂ) (hs : s.re ∈ Icc 0 1) (hy : |s.im| ≤ 6) :
    xi s ≠ 0 := by
  intro hz
  have hreq := necessary_at_zero hs hz
  obtain ⟨hmin,hmax⟩ := abs_le.mp hy
  have hsq : s.im^2 ≤ 36 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 6 - s.im) (by linarith : 0 ≤ 6 + s.im)]
  have h1 := sq_norm_sub_sq_im s
  have h2 := sq_norm_sub_sq_im (s-1)
  simp only [sub_im, one_im, sub_zero, sub_re, one_re] at h2
  have hprod : ‖s‖*‖s-1‖ ≤ 37 := by
    nlinarith [sq_nonneg (‖s‖-‖s-1‖), mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hu := mul_le_mul_of_nonneg_right hprod (by linarith [Real.pi_gt_three] : 0 ≤ (Real.pi-3)/6)
  linarith [Real.pi_lt_d2]

theorem energy_through_six {T : ℝ} (hT : T ≤ 6) : energy T = 0 := by
  apply (xi_fixed_height T weight (fun _ h => weight_pos h)).mpr
  intro q hq hy
  have hr := xi_right_bound q hq
  have hl := xi_right_bound (-q) ((xi_even _).trans hq)
  rw [neg_re] at hl
  apply False.elim
  apply xi_ne_zero_of_height_six (1/2+q) _ _ hq
  · simp [mem_Icc, add_re, div_ofNat_re]; constructor <;> linarith
  · simpa [add_im, div_ofNat_im] using hy.trans hT

/-- At all heights of magnitude at least seven, the numerical majorant
itself exceeds one, so this particular absolute estimate cannot exclude a zero. -/
theorem majorant_above_one {s : ℂ} (hy : 7 ≤ |s.im|) :
    1 < ‖s‖*‖s-1‖*((Real.pi-3)/6) := by
  have h1 := hy.trans (abs_im_le_norm s)
  have h2 : (7:ℝ) ≤ ‖s-1‖ := hy.trans (by simpa using abs_im_le_norm (s-1))
  have hp : (49:ℝ) ≤ ‖s‖*‖s-1‖ := by nlinarith [mul_nonneg (by linarith : 0 ≤ ‖s‖-7) (by linarith : 0 ≤ ‖s-1‖-7)]
  have hu := mul_le_mul_of_nonneg_right hp (by linarith [Real.pi_gt_three] : 0 ≤ (Real.pi-3)/6)
  linarith [Real.pi_gt_d2]

/-- The best integral bound obtained by replacing the Mellin integrand
pointwise by its absolute value is independent of the height. -/
theorem absolute_mass (s : ℂ) :
    (∫ t : ℝ in Ioi 0, ‖(t:ℂ)^(s/2-1)*modifiedTheta t‖)/2 = (completedRiemannZeta₀ s.re).re := by
  have he : (∫ t : ℝ in Ioi 0, ‖(t:ℂ)^(s/2-1)*modifiedTheta t‖) =
      ∫ t in Ioi 0, (M s.re t).re := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have him := congrArg Complex.im (kernel_conj t ht)
    simp only [conj_im] at him
    have hk : modifiedTheta t = ((modifiedTheta t).re : ℂ) := Complex.ext rfl (by simp; linarith)
    have hn : ‖modifiedTheta t‖ = (modifiedTheta t).re := by
      conv_lhs => rw [hk, norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ht)]
    change ‖(t:ℂ)^(s/2-1)*modifiedTheta t‖ = (M s.re t).re
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, hn, mreal _ t ht]
    simp only [sub_re, div_ofNat_re, one_re]
  rw [he, mint_re]
  ring

/-- One term of the actual theta series, integrated on 1 < t ≤ 2,
gives a positive lower bound on this absolute mass throughout the real strip. -/
theorem absolute_mass_floor (σ : ℝ) (hs : σ ∈ Icc 0 1) :
    Real.exp (-2*Real.pi)/4 ≤ (completedRiemannZeta₀ σ).re := by
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  let g := fun t => (M σ t).re
  have hg : IntegrableOn g (Ioi 0) := (mint σ).re
  have hnon : ∀ t : ℝ, 0 < t → 0 ≤ g t := by
    intro t ht
    dsimp [g]; rw [mreal _ _ ht]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (kernel_nonneg ht)
  have hlower (t : ℝ) (ht : t ∈ Ioc 1 2) : Real.exp (-2*Real.pi)/2 ≤ g t := by
    have ht0 : 0 < t := hsub ht
    have hh := HurwitzZeta.hasSum_int_evenKernel₀ 0 ht0
    have hk := hh.summable.le_tsum (1:ℤ) (fun j _ => by split_ifs <;> positivity)
    rw [hh.tsum_eq] at hk
    norm_num at hk
    have hK : Real.exp (-2*Real.pi) ≤ (modifiedTheta t).re := by
      rw [kernel_upper ht.1, ofReal_re]
      apply le_trans _ hk
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) Real.pi_pos.le]
    have hw : 1/2 ≤ t^(σ/2-1) := by
      calc
        (1:ℝ)/2 ≤ 1/t := by apply (le_div_iff₀ ht0).mpr; linarith [ht.2]
        _ = t^(-1:ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [hs.1])
    dsimp [g]
    rw [mreal _ _ ht0, div_eq_inv_mul]
    apply mul_le_mul (by simpa only [one_div] using hw) hK (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
  have h1 := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) hlower (hg.mono_set hsub)
  rw [Real.volume_real_Ioc_of_le (by norm_num), show (2:ℝ)-1=1 by norm_num, one_smul] at h1
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hnon _ ht
  have h2 := setIntegral_mono_set hg he (Filter.Eventually.of_forall hsub)
  change (∫ t in Ioc 1 2, g t) ≤ ∫ t in Ioi 0, (M σ t).re at h2
  rw [mint_re] at h2
  linarith

/-- Even the exact unsigned Mellin mass exceeds the exclusion threshold
after multiplication by |s(s−1)| at sufficiently large heights. -/
theorem absolute_mass_above_one (s : ℂ) (hs : s.re ∈ Icc 0 1)
    (hy : 2*Real.exp Real.pi ≤ |s.im|) :
    1 ≤ ‖s‖*‖s-1‖*(completedRiemannZeta₀ s.re).re := by
  have h1 := hy.trans (abs_im_le_norm s)
  have h2 : 2*Real.exp Real.pi ≤ ‖s-1‖ := hy.trans (by simpa using abs_im_le_norm (s-1))
  have he : Real.exp (-2*Real.pi)*(Real.exp Real.pi * Real.exp Real.pi) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hprod := mul_le_mul h1 h2 (by positivity) (norm_nonneg s)
  have h := mul_le_mul hprod (absolute_mass_floor _ hs) (by positivity) (by positivity)
  nlinarith only [h,he]

/-- Retain the imaginary component of the actual Mellin transform at a
zero. In centered coordinates the transverse reading is Im(q²) = 2xy. -/
theorem transverse_mellin_at_zero {q : ℂ} (hq : centeredXi q = 0) :
    (q^2).im = normSq ((1/2+q)*((1/2+q)-1)) *
      (completedRiemannZeta₀ (1/2+q)).im := by
  let s := (1/2 : ℂ)+q
  let a := s*(s-1)
  have hh : 1 + a*completedRiemannZeta₀ s = 0 := by
    simpa only [centeredXi, xi, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] using hq
  have hc : conj a + (normSq a : ℂ)*completedRiemannZeta₀ s = 0 := by
    calc
      _ = conj a * (1 + a*completedRiemannZeta₀ s) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (conj a), mul_conj]
      _ = 0 := by rw [hh, mul_zero]
  have hi := congrArg Complex.im hc
  simp only [add_im, conj_im, im_ofReal_mul, zero_im] at hi
  have ha : a = q^2 - 1/4 := by dsimp [a,s]; ring
  have h : a.im = (q^2).im := by rw [ha]; simp [div_ofNat_im]
  change _ = normSq a * _
  linarith

/-- The multiplicity-weighted increment in (31a), with the transverse
reading written in terms of the actual complex theta–Mellin transform. -/
theorem oriented_energy_increment (S T : ℝ) (hst : S ≤ T) :
    energy T - energy S = 2 * ∑ q ∈ representatives T \ representatives S,
      weight q * (normSq ((1/2+q)*((1/2+q)-1)) *
        (completedRiemannZeta₀ (1/2+q)).im)^2 := by
  rw [energy_increment S T hst, Wells.reflectionSum]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [transverse_mellin_at_zero ((mem_representatives q T).mp (Finset.mem_sdiff.mp hq).1).1]

/-- At an actual zero, the Mellin value is real exactly on the critical line. -/
theorem mellin_real_at_zero_iff_line {q : ℂ} (hq : centeredXi q = 0) :
    (completedRiemannZeta₀ (1/2+q)).im = 0 ↔ q.re = 0 := by
  have h := transverse_mellin_at_zero hq
  rw [Wells.square_imaginary_part] at h
  have hy : q.im ≠ 0 := by
    intro hi
    have hr : (q.re : ℂ) = q := Complex.ext rfl (by simp [hi])
    exact centeredXi_real_ne_zero q.re (hr ▸ hq)
  have hfactor : (1/2+q)*((1/2+q)-1) ≠ 0 := by
    intro hz
    unfold centeredXi xi at hq
    rw [hz, zero_mul, add_zero] at hq
    norm_num at hq
  constructor
  · intro hi
    rw [hi, mul_zero] at h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hy) with hf | hf
    · norm_num at hf
    · exact hf
  · intro hx
    rw [hx, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (normSq_pos.mpr hfactor).ne'

theorem mellin_real_at_all_zeros_iff_RH :
    (∀ q : ℂ, centeredXi q = 0 → (completedRiemannZeta₀ (1/2+q)).im = 0) ↔
      RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  exact ⟨fun h q hz => (mellin_real_at_zero_iff_line hz).mp (h q hz),
    fun h q hz => (mellin_real_at_zero_iff_line hz).mpr (h q hz)⟩

end Wells.XiReflection
#print axioms Wells.XiReflection.centeredXi_real_ne_zero
#print axioms Wells.XiReflection.centeredXi_conj
#print axioms Wells.XiReflection.xi_fixed_height
#print axioms Wells.XiReflection.xi_reflection_iff_RH
#print axioms Wells.XiReflection.energy_increment
#print axioms Wells.XiReflection.zero_increments_iff_RH
#print axioms Wells.XiReflection.energy_increment_formula
#print axioms Wells.XiReflection.energy_mono
#print axioms Wells.XiReflection.no_increase_iff_RH
#print axioms Wells.XiReflection.complex_mellin_bound
#print axioms Wells.XiReflection.necessary_at_zero
#print axioms Wells.XiReflection.xi_ne_zero_of_height_six
#print axioms Wells.XiReflection.energy_through_six
#print axioms Wells.XiReflection.majorant_above_one
#print axioms Wells.XiReflection.absolute_mass
#print axioms Wells.XiReflection.absolute_mass_floor
#print axioms Wells.XiReflection.absolute_mass_above_one
#print axioms Wells.XiReflection.transverse_mellin_at_zero
#print axioms Wells.XiReflection.oriented_energy_increment
#print axioms Wells.XiReflection.mellin_real_at_all_zeros_iff_RH
