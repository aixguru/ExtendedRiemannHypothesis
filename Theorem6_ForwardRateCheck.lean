module

public import Mathlib
public import Theorem6_FiveD4_NumberFields

@[expose] public section

/-! # Seeking a forward implication for the five-D₄ rate criterion

This module uses the same analytic continuation, section assembly, and current as
Theorem 6. It checks mirror observations at a single actual zero, derives a
sufficient sign condition from the local factorization, and checks the sign of
an actual ideal-norm summand in its half-plane of convergence.
-/

open Complex Filter Set
open scoped Topology NumberField ComplexConjugate
open Wells.Current Wells.FullView Wells.DedekindGerms Wells.FiveD4ActualZeta
open Wells.FiveD4NumberFields

noncomputable section
namespace Wells.ForwardRateCheck

variable (K : Type*) [Field K] [NumberField K]

/-- The five section readings on a straight path based at s. -/
def readingsAlong (Z : ℂ → ℂ) (s v : ℂ) (t : ℝ) : ℝ × ℝ :=
  assembleSignedRoots (coordinates Z (s + (t : ℂ) * v))

def ratesAlong (Z : ℂ → ℂ) (s v : ℂ) : ℝ × ℝ := deriv (readingsAlong Z s v) 0

theorem original_radial_clock (Z : ℂ → ℂ) (s : ℂ) :
    ratesAlong Z s (direction (center s)) = rates Z s := rfl

private theorem root_observation (P : Wells.SphericalObserver.Space) (sign : ℝ) :
    observe (vec 0 1 sign) P = P 1 + sign * P 2 := by
  simp [observe,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm,mul_comm]

/-- Recover the phase 2 and phase 6 shares from the contrast axis of the reduced state. -/
def phaseShares (f g : ℂ) : ℝ × ℝ :=
  let z := observe (vec 0 0 1) (stateOf f g)
  ((1 + z) / 2, (1 - z) / 2)

private theorem contrast_observation (P : Wells.SphericalObserver.Space) :
    observe (vec 0 0 1) P = P 2 := by
  simp [observe,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm,mul_comm]

/-- Off simultaneous vanishing this definition is exactly the original ratio of route energies. -/
theorem phase_shares_are_energy_ratios (f g : ℂ) (h : 0 < normSq (f+g) + normSq (f-g)) :
    phaseShares f g = (normSq (f+g) / (normSq (f+g) + normSq (f-g)),
      normSq (f-g) / (normSq (f+g) + normSq (f-g))) := by
  have hfg : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! hf
    simp [hf.1,hf.2] at h
  rw [phaseShares,from_completed_pair f g hfg,contrast_observation]
  change ((1 + (normSq (f+g) - normSq (f-g)) / _) / 2,
          (1 - (normSq (f+g) - normSq (f-g)) / _) / 2) = _
  apply Prod.ext <;> dsimp only <;> field_simp [h.ne'] <;> ring

theorem phase_shares_sum (f g : ℂ) : (phaseShares f g).1 + (phaseShares f g).2 = 1 := by
  unfold phaseShares
  dsimp only
  ring

/-- Each normalized phase contribution lies between zero and one, including at common zeros. -/
theorem phase_shares_mem_unitInterval (f g : ℂ) :
    (phaseShares f g).1 ∈ Icc (0:ℝ) 1 ∧ (phaseShares f g).2 ∈ Icc (0:ℝ) 1 := by
  have h₂ := normSq_nonneg (f+g)
  have h₆ := normSq_nonneg (f-g)
  by_cases ht : 0 < normSq (f+g) + normSq (f-g)
  · rw [phase_shares_are_energy_ratios f g ht]
    exact ⟨⟨div_nonneg h₂ ht.le, (div_le_one ht).mpr (le_add_of_nonneg_right h₆)⟩,
      ⟨div_nonneg h₆ ht.le, (div_le_one ht).mpr (le_add_of_nonneg_left h₂)⟩⟩
  · have h_add : f + g = 0 := normSq_eq_zero.mp (by linarith)
    have h_sub : f - g = 0 := normSq_eq_zero.mp (by linarith)
    have hf : f = 0 := by linear_combination (h_add + h_sub) / 2
    have hh : phaseShares f g = (1/2, 1/2) := by
      rw [phaseShares, contrast_observation, hf]
      simp [stateOf, chart, vec, EuclideanSpace.equiv]
    rw [hh]
    norm_num [mem_Icc]

/-- At every zero, including a multiple zero, the reduced pair has both shares exactly one half. -/
theorem phase_shares_at_zero {Z : ℂ → ℂ} {s : ℂ} (hz : Z s = 0) :
    phaseShares (Z s) (deriv Z s) = (1/2,1/2) := by
  unfold phaseShares
  rw [contrast_observation,hz]
  simp [stateOf,chart,vec,EuclideanSpace.equiv]

/-- Directional changes of the two shares on one clock through the same field zero. -/
theorem phase_share_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (v : ℂ) :
    let m : ℝ := multiplicity K hZ s hs
    HasDerivAt (fun t : ℝ => phaseShares (Z (s + (t:ℂ)*v)) (deriv Z (s + (t:ℂ)*v)))
      (v.re / m, -v.re / m) 0 := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hs
  have hc := projected_velocity_of_factor (multiplicity_pos K hZ hs hz) hB hb hf v 0 0 1
  simp only [zero_mul,one_mul,zero_add] at hc
  dsimp only
  convert ((hc.const_add 1).div_const 2).prodMk ((hc.const_sub 1).div_const 2) using 1
  all_goals first
    | (funext t; rfl)
    | (apply Prod.ext <;> ring)

theorem same_zero_directional_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (v : ℂ) :
    let m : ℝ := multiplicity K hZ s hs
    HasDerivAt (readingsAlong Z s v)
      (2 * (v.im + v.re) / m, 2 * (v.im - v.re) / m) 0 := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hs
  have hm := multiplicity_pos K hZ hs hz
  have hp := projected_velocity_of_factor hm hB hb hf v 0 1 1
  have hn := projected_velocity_of_factor hm hB hb hf v 0 1 (-1)
  change HasDerivAt (fun t : ℝ => readingsAlong Z s v t) _ 0
  simpa [readingsAlong,assembleSignedRoots_eq,coordinates,root_observation,sub_eq_add_neg] using
    hp.prodMk hn

/-- The zero is held fixed. Reflecting the direction interchanges the two derivatives. -/
theorem mirror_at_same_zero {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (v : ℂ) :
    ratesAlong Z s (Wells.reflect v) = ((ratesAlong Z s v).2, (ratesAlong Z s v).1) := by
  simp only [ratesAlong, (same_zero_directional_rates K hZ hs hz _).deriv]
  simp [Wells.reflect,sub_eq_add_neg]

def gap (Z : ℂ → ℂ) (s v : ℂ) : ℝ := (ratesAlong Z s v).1 - (ratesAlong Z s v).2

private theorem gap_eq {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (v : ℂ) :
    gap Z s v = 4 * v.re / (multiplicity K hZ s hs : ℝ) := by
  rw [gap,ratesAlong,(same_zero_directional_rates K hZ hs hz v).deriv]
  dsimp only
  ring

/-- A quarter-turn pair on the same unit clock. The squared gaps keep the whole
directional magnitude even when the radial gap itself vanishes. -/
theorem orthogonal_gap_squares {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (v : ℂ) (hv : ‖v‖ = 1) :
    gap Z s v ^ 2 + gap Z s (I*v) ^ 2 = 16 / (multiplicity K hZ s hs : ℝ)^2 := by
  rw [gap_eq K hZ hs hz, gap_eq K hZ hs hz, mul_re, I_re,I_im,zero_mul,one_mul,zero_sub]
  have hn : v.re^2 + v.im^2 = 1 := by
    have h := Complex.sq_norm v
    rw [hv] at h
    simpa [normSq_apply,pow_two] using h.symm
  calc
    _ = 16 / (multiplicity K hZ s hs : ℝ)^2 * (v.re^2 + v.im^2) := by ring
    _ = _ := by rw [hn,mul_one]

def strip : Set ℂ := re ⁻¹' Ioo (0:ℝ) 1

private theorem open_strip : IsOpen strip := continuous_re.isOpen_preimage _ isOpen_Ioo

private theorem ne_pole {s : ℂ} (h : s ∈ strip) : s ≠ 1 := by
  intro he
  exact (ne_of_lt h.2) (by simp [he])

/-- Outward signed current from the two original route energies in (3), (7), (12). -/
def outward (F : ℂ → ℂ) (s : ℂ) : ℝ := (s.re - 1/2) * current F s

private theorem continuous_outward {F : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ F s) :
    ContinuousAt (outward F) s := by
  have hr := continuous_re.continuousAt (x := s)
  have ha := hf.continuousAt
  have hd := hf.deriv.continuousAt
  unfold outward current routeCurrent
  exact (hr.sub continuousAt_const).mul
    ((continuous_normSq.continuousAt.comp (ha.add hd)).sub
      (continuous_normSq.continuousAt.comp (ha.sub hd)))

/-- An off-line zero forces a strictly inward current at points arbitrarily close
to it on the same horizontal line, for every locally nonvanishing completion factor. -/
theorem inward_witness {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ∈ strip) (hz : Z s = 0) (hx : s.re ≠ 1/2)
    (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, |h| < ε ∧ s + (h : ℂ) ∈ strip ∧ outward (fun u => G u * Z u) (s+h) < 0 := by
  have hp := ne_pole hs
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hp
  obtain ⟨n,hm⟩ := Nat.exists_eq_succ_of_ne_zero (multiplicity_pos K hZ hp hz).ne'
  rw [hm] at hf
  let F := fun u => G u * Z u
  have hgf : F =ᶠ[𝓝 s] fun u => (u-s)^(n+1) * (G u * B u) := by
    filter_upwards [hf] with u hu
    change G u * Z u = (u-s)^n.succ * (G u * B u)
    rw [hu]
    ring
  have hsgn := lemma5_sign (hg.mul hB) (mul_ne_zero hg0 hb) hgf
  rcases lt_or_gt_of_ne hx with hleft | hright
  · let b := min ε (1/2-s.re)
    have hsmall : ∀ᶠ h : ℝ in 𝓝 0, h < b := eventually_lt_nhds (lt_min hε (sub_pos.mpr hleft))
    have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hp',hb',hσ⟩ := (hpos.and ((hsmall.filter_mono nhdsWithin_le_nhds).and
      (hsgn.filter_mono nhdsWithin_le_nhds))).exists
    have hmiddle : s.re+h < 1/2 := by linarith [lt_of_lt_of_le hb' (min_le_right _ _)]
    refine ⟨h,by rw [abs_of_pos hp']; exact lt_of_lt_of_le hb' (min_le_left _ _), ?_, ?_⟩
    · change 0 < s.re+h ∧ s.re+h < 1
      exact ⟨add_pos hs.1 hp',lt_trans hmiddle (by norm_num)⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hmiddle) (hσ.2 hp')
  · let b := max (-ε) (1/2-s.re)
    have hsmall : ∀ᶠ h : ℝ in 𝓝 0, b < h := eventually_gt_nhds (max_lt (neg_lt_zero.mpr hε) (sub_neg.mpr hright))
    have hneg : ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 := self_mem_nhdsWithin
    obtain ⟨h,hn,hb',hσ⟩ := (hneg.and ((hsmall.filter_mono nhdsWithin_le_nhds).and
      (hsgn.filter_mono nhdsWithin_le_nhds))).exists
    have hmiddle : 1/2 < s.re+h := by linarith [lt_of_le_of_lt (le_max_right _ _) hb']
    refine ⟨h,by rw [abs_of_neg hn]; linarith [lt_of_le_of_lt (le_max_left _ _) hb'], ?_, ?_⟩
    · change 0 < s.re+h ∧ s.re+h < 1
      exact ⟨lt_trans (by norm_num) hmiddle,by linarith [hs.2]⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hmiddle) (hσ.1 hn)

/-- A sign theorem on a dense set anywhere in the strip would suffice.
The sign is an explicit premise. No zero-location theorem is used. -/
theorem rates_from_dense_outward_current {Z G : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hg : ∀ s ∈ strip, AnalyticAt ℂ G s ∧ G s ≠ 0) {D : Set ℂ} (hd : Dense D)
    (hord : ∀ s ∈ D, s ∈ strip → 0 ≤ outward (fun u => G u * Z u) s) : RateCriterion Z := by
  intro s hs
  have hs' : s ∈ strip := ⟨hs.1,hs.2.1⟩
  apply (field_rates_equal_iff K hZ (ne_pole hs') hs.2.2).mpr
  by_contra hx
  obtain ⟨h, _, hu, hin⟩ := inward_witness K hZ hs' hs.2.2 hx (hg s hs').1 (hg s hs').2
    (by norm_num : (0:ℝ) < 1)
  let u := s + (h:ℂ)
  have hzc := hZ.holomorphic.analyticOnNhd isOpen_compl_singleton u (ne_pole hu)
  have hc := continuous_outward ((hg u hu).1.mul hzc)
  have hlocal : ∀ᶠ t in 𝓝 u, t ∈ strip := open_strip.mem_nhds hu
  have hnear : {t | t ∈ strip ∧ outward (fun w => G w * Z w) t < 0} ∈ 𝓝 u :=
    hlocal.and (hc.eventually (eventually_lt_nhds hin))
  obtain ⟨t, htD, hts, htin⟩ := hd.inter_nhds_nonempty hnear
  exact (not_lt_of_ge (hord t htD hts)) htin

private theorem conjugate_derivative {Z : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt Z d (conj z)) :
    HasDerivAt (fun u => conj (Z (conj u))) (conj d) z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_conj.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (α := ℂ) (a := 0) (s := {0}ᶜ)] with u hu
      simpa using hu
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := (continuous_conj.tendsto d).comp (h.tendsto_slope_zero.comp hc)
  simpa [Function.comp_def,smul_eq_mul] using ht

private theorem conjugate_ideal_term (a : NonzeroIdeal K) (s : ℂ) :
    conj (idealTerm K a (conj s)) = idealTerm K a s := by
  have ha : (Ideal.absNorm a.1 : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_pos.ne
  unfold idealTerm
  rw [← map_neg, ← conj_cpow _ _ ha, map_natCast]

/-- The conjugation symmetry is derived from this field's ideal series and uniqueness of continuation. -/
theorem conjugation_of_ideal_series {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ} (hs : s ≠ 1) :
    Z (conj s) = conj (Z s) := by
  have hW : IsContinuation K (fun u => conj (Z (conj u))) := by
    constructor
    · intro u hu
      have hn : conj u ≠ 1 := by
        intro h
        exact hu (by simpa using congrArg (fun w : ℂ => conj w) h)
      have h := hZ.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds hn)
      exact (conjugate_derivative h.hasDerivAt).differentiableAt.differentiableWithinAt
    · intro u hu
      simpa only [conjugate_ideal_term] using Complex.hasSum_conj'.mpr (hZ.series (conj u) hu)
  have he := continuation_unique K hZ hW (show s ∈ ({1}ᶜ : Set ℂ) from hs)
  simpa using (congrArg (fun w : ℂ => conj w) he).symm

/-- Sign tests at strictly positive heights suffice for all heights, including zero.
Continuity covers height zero and the field's ideal series supplies conjugate symmetry. -/
theorem all_heights_from_upper_dense_current {Z G : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hg : ∀ s ∈ strip, AnalyticAt ℂ G s ∧ G s ≠ 0) {D : Set ℂ} (hd : Dense D)
    (hord : ∀ s ∈ D, s ∈ strip → 0 < s.im → 0 ≤ outward (fun u => G u * Z u) s) :
    RateCriterion Z := by
  let F := fun u => G u * Z u
  have hcont (u : ℂ) (hu : u ∈ strip) : ContinuousAt (outward F) u := by
    have ha := hZ.holomorphic.analyticOnNhd isOpen_compl_singleton u (ne_pole hu)
    exact continuous_outward ((hg u hu).1.mul ha)
  have hsign (u : ℂ) (hu : u ∈ strip) (hy : 0 < u.im) : 0 ≤ outward F u := by
    by_contra! hn
    have hstrip : ∀ᶠ w in 𝓝 u, w ∈ strip := open_strip.mem_nhds hu
    have hup : ∀ᶠ w in 𝓝 u, 0 < w.im := continuous_im.continuousAt.eventually (eventually_gt_nhds hy)
    have hnear := hstrip.and (hup.and ((hcont u hu).eventually (eventually_lt_nhds hn)))
    obtain ⟨w,hwD,hws,hwy,hwn⟩ := hd.inter_nhds_nonempty hnear
    exact (not_lt_of_ge (hord w hwD hws hwy)) hwn
  have hline (s : ℂ) (hs : s ∈ strip) (hz : Z s = 0) (hy : 0 ≤ s.im) : s.re = 1/2 := by
    by_contra hx
    obtain ⟨h,_,hu,hin⟩ := inward_witness K hZ hs hz hx (hg s hs).1 (hg s hs).2 (zero_lt_one' ℝ)
    let u := s + (h:ℂ)
    have hstrip : ∀ᶠ w in 𝓝 u, w ∈ strip := open_strip.mem_nhds hu
    have hneg : ∀ᶠ w in 𝓝 u, w ∈ strip ∧ outward F w < 0 :=
      hstrip.and ((hcont u hu).eventually (eventually_lt_nhds hin))
    have hmove : Continuous (fun t : ℝ => u + (t:ℂ)*I) := by fun_prop
    have ht : Tendsto (fun t : ℝ => u + (t:ℂ)*I) (𝓝 0) (𝓝 u) := by simpa using hmove.tendsto 0
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,htpos,hws,hwn⟩ := (hpos.and ((ht.eventually hneg).filter_mono nhdsWithin_le_nhds)).exists
    have hwy : 0 < (u + (t:ℂ)*I).im := by simpa [u] using add_pos_of_nonneg_of_pos hy htpos
    exact (not_lt_of_ge (hsign _ hws hwy)) hwn
  intro s hs
  have hs' : s ∈ strip := ⟨hs.1,hs.2.1⟩
  apply (field_rates_equal_iff K hZ (ne_pole hs') hs.2.2).mpr
  by_cases hy : 0 ≤ s.im
  · exact hline s hs' hs.2.2 hy
  · have hz : Z (conj s) = 0 := by rw [conjugation_of_ideal_series K hZ (ne_pole hs'),hs.2.2,map_zero]
    exact hline (conj s) hs' hz (by simpa using (neg_nonneg.mpr (le_of_not_ge hy)))

def rationalPoint (p : ℚ × ℚ) : ℂ := ⟨p.1,p.2⟩

/-- A concrete countable family of tests suffices. The assumption is one sign
inequality at every rational pair in the open upper half of the strip. -/
theorem all_heights_from_positive_rational_tests {Z G : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hg : ∀ s ∈ strip, AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hord : ∀ a b : ℚ, 0 < a → a < 1 → 0 < b →
      0 ≤ outward (fun u => G u * Z u) (rationalPoint (a,b))) : RateCriterion Z := by
  have hd : Dense (range rationalPoint) := equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ)))
    equivRealProdCLM.symm.continuous
  apply all_heights_from_upper_dense_current K hZ hg hd
  rintro _ ⟨⟨a,b⟩,rfl⟩ hu hy
  change 0 < (a:ℝ) ∧ (a:ℝ) < 1 at hu
  change 0 < (b:ℝ) at hy
  exact hord a b (by exact_mod_cast hu.1) (by exact_mod_cast hu.2) (by exact_mod_cast hy)

/-- The real projection of an actual term of the ideal-norm series. -/
theorem ideal_term_real_part (a : NonzeroIdeal K) (s : ℂ) :
    let n : ℝ := Ideal.absNorm a.1
    (idealTerm K a s).re = Real.exp (-s.re * Real.log n) * Real.cos (s.im * Real.log n) := by
  have hn : Ideal.absNorm a.1 ≠ 0 := fun h => a.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnC : (Ideal.absNorm a.1 : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [idealTerm, cpow_def_of_ne_zero hnC, ← Complex.natCast_log, exp_re,
    re_ofReal_mul,im_ofReal_mul,neg_re,neg_im]
  simp [mul_comm]

def twoIdeal : NonzeroIdeal K :=
  ⟨Ideal.span {(2 : 𝓞 K)}, fun h => (by norm_num : (2:𝓞 K) ≠ 0) (Ideal.span_singleton_eq_bot.mp h)⟩

private theorem norm_two_ideal_gt_one : 1 < Ideal.absNorm (twoIdeal K).1 := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  change 1 < Ideal.absNorm (Ideal.span {(2 : 𝓞 K)})
  rw [Ideal.absNorm_span_singleton,show (2:𝓞 K) = algebraMap ℤ (𝓞 K) (2:ℤ) by norm_num,
    Algebra.norm_algebraMap_of_basis b,Int.natAbs_pow,← Module.finrank_eq_card_basis b]
  have h : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
  exact one_lt_pow₀ (by decide) h.ne'

/-- The ideal (2) has a negative real projection at an explicit height on Re(s)=2,
inside the defining series' domain. This statement concerns one summand. -/
theorem negative_ideal_term_at_some_height :
    ∃ s : ℂ, s.re = 2 ∧ 0 < s.im ∧ (idealTerm K (twoIdeal K) s).re < 0 := by
  let n : ℝ := Ideal.absNorm (twoIdeal K).1
  have hn : 1 < n := by dsimp only [n]; exact_mod_cast norm_two_ideal_gt_one K
  have hl := Real.log_pos hn
  let t := Real.pi / Real.log n
  have ht : 0 < t := div_pos Real.pi_pos hl
  refine ⟨⟨2,t⟩,rfl,ht,?_⟩
  rw [ideal_term_real_part]
  change Real.exp _ * Real.cos (t * Real.log n) < 0
  rw [div_mul_cancel₀ _ hl.ne', Real.cos_pi, mul_neg_one, neg_lt_zero]
  exact Real.exp_pos _

end Wells.ForwardRateCheck
end

#print axioms Wells.ForwardRateCheck.same_zero_directional_rates
#print axioms Wells.ForwardRateCheck.phase_shares_are_energy_ratios
#print axioms Wells.ForwardRateCheck.phase_shares_sum
#print axioms Wells.ForwardRateCheck.phase_shares_mem_unitInterval
#print axioms Wells.ForwardRateCheck.phase_shares_at_zero
#print axioms Wells.ForwardRateCheck.phase_share_rates
#print axioms Wells.ForwardRateCheck.mirror_at_same_zero
#print axioms Wells.ForwardRateCheck.orthogonal_gap_squares
#print axioms Wells.ForwardRateCheck.inward_witness
#print axioms Wells.ForwardRateCheck.rates_from_dense_outward_current
#print axioms Wells.ForwardRateCheck.conjugation_of_ideal_series
#print axioms Wells.ForwardRateCheck.all_heights_from_upper_dense_current
#print axioms Wells.ForwardRateCheck.all_heights_from_positive_rational_tests
#print axioms Wells.ForwardRateCheck.negative_ideal_term_at_some_height
