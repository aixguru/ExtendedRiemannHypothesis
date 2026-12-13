module

public import Mathlib
public import Theorem6_FiveD4_ActualZeta
public import Theorem6_DedekindGerms

@[expose] public section

/-! # Theorem 6 for Dedekind zeta functions

The two signed rates are derivatives of the five section readings of the actual
holomorphic germ. At the center we use the manuscript's upward unit direction.
On the real axis the signed same-height reflection displacement supplies the part
lost by the imaginary part of the square. The hypotheses defining a continuation
use the ideal-norm series of K and contain no restriction on its zeros.
-/

open Complex Filter Set
open scoped Topology BigOperators ComplexConjugate
open Wells.FullView Wells.FiveD4ActualZeta Wells.DedekindGerms

noncomputable section
namespace Wells.FiveD4NumberFields

def center (s : ℂ) : ℂ := s - 1/2

/-- The unit outward radial direction away from the origin and the upward unit
direction at the origin, where all radial angles meet. -/
def direction (p : ℂ) : ℂ := if p = 0 then I else p / (‖p‖ : ℂ)

theorem direction_unit (p : ℂ) : ‖direction p‖ = 1 := by
  by_cases h : p = 0
  · simp [direction,h]
  · simp [direction,h,norm_div,Real.norm_eq_abs]

private theorem direction_re_zero_iff (p : ℂ) :
    (direction p).re = 0 ↔ p.re = 0 := by
  by_cases h : p = 0
  · simp [direction,h]
  · simp [direction,h,div_ofReal_re,div_eq_zero_iff]

/-- The root support and axes are exactly those of the Flower readout. -/
def coordinates (Z : ℂ → ℂ) (u : ℂ) : Axis → ℝ :=
  let P := stateOf (Z u) (deriv Z u)
  ![P 1, P 0, 0, 0, P 2]

def readings (Z : ℂ → ℂ) (s : ℂ) (t : ℝ) : ℝ × ℝ :=
  assembleSignedRoots (coordinates Z (s + (t : ℂ) * direction (center s)))

def rates (Z : ℂ → ℂ) (s : ℂ) : ℝ × ℝ := deriv (readings Z s) 0

private theorem observe_root (P : Wells.SphericalObserver.Space) (b : ℝ) :
    observe (vec 0 1 b) P = P 1 + b * P 2 := by
  simp [observe, vec, PiLp.inner_apply, Fin.sum_univ_succ,
    EuclideanSpace.equiv, real_inner_comm, mul_comm]

/-- Both derivatives come from the same point, clock and analytic factor. -/
theorem rates_of_factor {Z B : ℂ → ℂ} {s : ℂ} {m : ℕ} (hm : 0 < m)
    (hB : AnalyticAt ℂ B s) (hb : B s ≠ 0)
    (hf : Z =ᶠ[𝓝 s] fun u => (u-s)^m * B u) :
    let v := direction (center s)
    HasDerivAt (readings Z s)
      (2 * (v.im + v.re) / (m : ℝ), 2 * (v.im - v.re) / (m : ℝ)) 0 := by
  let v := direction (center s)
  have hp := projected_velocity_of_factor hm hB hb hf v 0 1 1
  have hn := projected_velocity_of_factor hm hB hb hf v 0 1 (-1)
  change HasDerivAt (fun t : ℝ => readings Z s t) _ 0
  simpa [readings, assembleSignedRoots_eq, coordinates, observe_root, v, sub_eq_add_neg] using
    hp.prodMk hn

/-- Multiplying by any analytic completion factor nonzero at the zero preserves the rates. -/
theorem completion_preserves_rates {Z B G : ℂ → ℂ} {s : ℂ} {m : ℕ} (hm : 0 < m)
    (hB : AnalyticAt ℂ B s) (hb : B s ≠ 0)
    (hf : Z =ᶠ[𝓝 s] fun u => (u-s)^m * B u) (hG : AnalyticAt ℂ G s) (hg : G s ≠ 0) :
    rates (fun u => G u * Z u) s = rates Z s := by
  have hgf : (fun u => G u * Z u) =ᶠ[𝓝 s] fun u => (u-s)^m * (G u * B u) := by
    filter_upwards [hf] with u hu
    rw [hu]
    ring
  exact (rates_of_factor hm (hG.mul hB) (mul_ne_zero hg hb) hgf).deriv.trans
    (rates_of_factor hm hB hb hf).deriv.symm

variable (K : Type*) [Field K] [NumberField K]

theorem field_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ} (hs : s ≠ 1) (hz : Z s = 0) :
    let m : ℝ := multiplicity K hZ s hs
    let v := direction (center s)
    HasDerivAt (readings Z s) (2 * (v.im + v.re) / m, 2 * (v.im - v.re) / m) 0 := by
  obtain ⟨B, hB, hb, hf⟩ := local_factor K hZ hs
  exact rates_of_factor (multiplicity_pos K hZ hs hz) hB hb hf

/-- On the punctured plane these are the explicit two signed radial rates in (33c). -/
theorem radial_rates_off_center {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hp : center s ≠ 0) :
    let p := center s
    let m : ℝ := multiplicity K hZ s hs
    rates Z s = (2 * (p.im + p.re) / (m * ‖p‖), 2 * (p.im - p.re) / (m * ‖p‖)) := by
  dsimp only
  rw [rates, (field_rates K hZ hs hz).deriv]
  rw [direction,if_neg hp,div_ofReal_im,div_ofReal_re]
  apply Prod.ext <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem field_rate_gap {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) :
    (rates Z s).1 - (rates Z s).2 = 4 * (direction (center s)).re /
      (multiplicity K hZ s hs : ℝ) := by
  rw [rates, (field_rates K hZ hs hz).deriv]
  dsimp only
  ring

theorem field_rates_equal_iff {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) :
    (rates Z s).1 = (rates Z s).2 ↔ s.re = 1/2 := by
  have hm : (multiplicity K hZ s hs : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos K hZ hs hz).ne'
  rw [← sub_eq_zero, field_rate_gap K hZ hs hz]
  simp [div_eq_zero_iff, hm, direction_re_zero_iff, center, sub_re, sub_eq_zero]

/-- At the real center the chosen vertical clock gives equal well-defined derivatives. -/
theorem central_zero_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) (hz : Z (1/2) = 0) :
    let m : ℝ := multiplicity K hZ (1/2) (by norm_num)
    rates Z (1/2) = (2 / m, 2 / m) := by
  rw [rates, (field_rates K hZ (by norm_num : (1/2 : ℂ) ≠ 1) hz).deriv]
  simp [center,direction]

/-- On either open half of the real axis the absolute gap is 4/m. -/
theorem real_off_center_gap {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hy : s.im = 0) (hx : s.re ≠ 1/2) :
    |(rates Z s).1 - (rates Z s).2| = 4 / (multiplicity K hZ s hs : ℝ) := by
  let p := center s
  have hp_re : p.re ≠ 0 := by simpa [p,center,sub_re,sub_eq_zero] using hx
  have hp_im : p.im = 0 := by simpa [p,center] using hy
  have hp : p ≠ 0 := by intro h; exact hp_re (by simp [h])
  have hnorm : ‖p‖ = |p.re| := by
    rw [norm_def,normSq_apply,hp_im]
    simpa [pow_two] using Real.sqrt_sq_eq_abs p.re
  have hdir : |(direction p).re| = 1 := by
    rw [direction, if_neg hp, div_ofReal_re, abs_div, hnorm, abs_abs, div_self (abs_ne_zero.mpr hp_re)]
  rw [field_rate_gap K hZ hs hz, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), hdir,
    mul_one, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Signed displacement from the reflected point is the reading on the real axis. -/
def transverse (p : ℂ) : ℝ :=
  if p.im = 0 then (p - Wells.reflect p).re else (p^2).im

def heightFactor (y : ℝ) : ℝ := if y = 0 then 1 else y

theorem transverse_formula (p : ℂ) : transverse p = 2 * p.re * heightFactor p.im := by
  by_cases h : p.im = 0 <;> simp [transverse,heightFactor,h,Wells.reflect,Wells.square_imaginary_part]
  ring

theorem transverse_zero_iff (p : ℂ) : transverse p = 0 ↔ Wells.reflect p = p := by
  rw [Wells.reflection_fixed_iff,transverse_formula]
  by_cases h : p.im = 0 <;> simp [heightFactor,h]

theorem transverse_reflect (p : ℂ) : transverse (Wells.reflect p) = -transverse p := by
  simp [transverse_formula,Wells.reflect]

/-- The reflection identity with the unit radial gap, including the central zero. -/
theorem reflection_from_five_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) :
    2 * transverse (center s) = (multiplicity K hZ s hs : ℝ) * ‖center s‖ *
      heightFactor (center s).im * ((rates Z s).1 - (rates Z s).2) := by
  rw [transverse_formula,field_rate_gap K hZ hs hz]
  have hm : (multiplicity K hZ s hs : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos K hZ hs hz).ne'
  by_cases h : center s = 0
  · simp [h]
  · rw [direction,if_neg h,div_ofReal_re]
    field_simp [hm,norm_ne_zero_iff.mpr h] <;> ring

/-- The manuscript's factor 2 and its positive weights apply at every height. -/
def reflectionEnergy (S : Finset ℂ) (w : ℂ → ℝ) : ℝ :=
  2 * ∑ p ∈ S, w p * (transverse p)^2

theorem recovers_original_sum (S : Finset ℂ) (w : ℂ → ℝ) (hy : ∀ p ∈ S, p.im ≠ 0) :
    reflectionEnergy S w = Wells.reflectionSum S w := by
  unfold reflectionEnergy Wells.reflectionSum
  congr 1
  exact Finset.sum_congr rfl fun p hp => by simp [transverse,hy p hp]

theorem reflection_energy_zero_iff (S : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ p ∈ S, 0 < w p) :
    reflectionEnergy S w = 0 ↔ ∀ p ∈ S, Wells.reflect p = p := by
  have hnonneg : ∀ p ∈ S, 0 ≤ w p * (transverse p)^2 := fun p hp => mul_nonneg (hw p hp).le (sq_nonneg _)
  rw [reflectionEnergy,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h p hp
    have ht := (mul_eq_zero.mp (h p hp)).resolve_left (hw p hp).ne'
    rw [pow_two, mul_eq_zero, or_self] at ht
    exact (transverse_zero_iff p).mp ht
  · intro h p hp
    simp [(transverse_zero_iff p).mpr (h p hp)]

/-- A finite set can use both signs of height. No cutoff or choice of representatives
is needed: its singleton instances detect each zero, including a real one. -/
def StripZero (Z : ℂ → ℂ) (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1 ∧ Z s = 0

private theorem ne_pole_of_strip {Z : ℂ → ℂ} {s : ℂ} (h : StripZero Z s) : s ≠ 1 := by
  intro he
  exact (ne_of_lt h.2.1) (by simp [he])

def RateCriterion (Z : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, StripZero Z s → (rates Z s).1 = (rates Z s).2

def ReflectionCriterion (Z : ℂ → ℂ) : Prop :=
  ∀ S : Finset ℂ, (∀ p ∈ S, StripZero Z (p + 1/2)) →
    ∀ w : ℂ → ℝ, (∀ p ∈ S, 0 < w p) → reflectionEnergy S w = 0

/-- The field-specific ERH statement quantifies over the analytic continuation
of this field's own ideal series and all zeros in its open critical strip. -/
def ExtendedRH : Prop := ∀ Z : ℂ → ℂ, IsContinuation K Z →
    ∀ s : ℂ, StripZero Z s → s.re = 1/2

theorem reflection_criterion_iff (Z : ℂ → ℂ) :
    ReflectionCriterion Z ↔ ∀ s : ℂ, StripZero Z s → s.re = 1/2 := by
  constructor
  · intro hall s hs
    let p := center s
    have hS : ∀ q ∈ ({p} : Finset ℂ), StripZero Z (q + 1/2) := by
      simpa [p,center] using hs
    let w : ℂ → ℝ := fun _ => 1
    have hw : ∀ q ∈ ({p} : Finset ℂ), 0 < w q := by simp [w]
    have hfixed := (reflection_energy_zero_iff {p} w hw).mp (hall {p} hS w hw) p (by simp)
    simpa [p,center,sub_re,sub_eq_zero] using (Wells.reflection_fixed_iff p).mp hfixed
  · intro hall S hS w hw
    apply (reflection_energy_zero_iff S w hw).mpr
    intro p hp
    apply (Wells.reflection_fixed_iff p).mpr
    have h := hall _ (hS p hp)
    simpa [add_re] using h

theorem rate_criterion_iff {Z : ℂ → ℂ} (hZ : IsContinuation K Z) :
    RateCriterion Z ↔ ∀ s : ℂ, StripZero Z s → s.re = 1/2 :=
  forall_congr' fun _ => imp_congr_right fun h =>
    field_rates_equal_iff K hZ (ne_pole_of_strip h) h.2.2

theorem rates_iff_reflection {Z : ℂ → ℂ} (hZ : IsContinuation K Z) :
    RateCriterion Z ↔ ReflectionCriterion Z :=
  (rate_criterion_iff K hZ).trans (reflection_criterion_iff Z).symm

theorem field_criterion_iff_extendedRH :
    (∀ Z : ℂ → ℂ, IsContinuation K Z → RateCriterion Z) ↔ ExtendedRH K :=
  forall_congr' fun _ => imp_congr_right fun hZ => rate_criterion_iff K hZ

theorem field_reflection_iff_extendedRH :
    (∀ Z : ℂ → ℂ, IsContinuation K Z → ReflectionCriterion Z) ↔ ExtendedRH K :=
  forall_congr' fun Z => imp_congr_right fun _ => reflection_criterion_iff Z

/-- A compact subset away from the pole contains only finitely many zeros. -/
theorem finite_window_zeros {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {W : Set ℂ}
    (hc : IsCompact W) (hp : (1 : ℂ) ∉ W) : (W ∩ {s | Z s = 0}).Finite := by
  let A := W ∩ {s | Z s = 0}
  have hA : IsClosed A ∧ IsDiscrete A := by
    apply isClosed_and_discrete_iff.mpr
    intro s
    apply disjoint_principal_right.mpr
    by_cases hs : s ∈ W
    · have h1 : s ≠ 1 := fun h => hp (h ▸ hs)
      have ha := hZ.holomorphic.analyticOnNhd isOpen_compl_singleton s h1
      have hne := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left (nonzero_germ K hZ h1)
      filter_upwards [hne] with u hu
      exact fun h => hu h.2
    · have hout : Wᶜ ∈ 𝓝 s := hc.isClosed.isOpen_compl.mem_nhds hs
      filter_upwards [mem_nhdsWithin_of_mem_nhds hout] with u hu
      exact fun h => hu h.1
  exact (hc.of_isClosed_subset hA.1 inter_subset_left).finite hA.2

/-- The height window is closed on both axes, including at T = 0. -/
def window (δ T : ℝ) : Set ℂ := Icc δ (1-δ) ×ℂ Icc (-T) T

theorem window_avoids_pole {δ : ℝ} (hδ : 0 < δ) (T : ℝ) : (1 : ℂ) ∉ window δ T := by
  intro h
  have hright : (1 : ℂ).re ≤ 1-δ := h.1.2
  simp only [one_re] at hright
  linarith

def windowZeros {Z : ℂ → ℂ} (hZ : IsContinuation K Z) (δ T : ℝ) (hδ : 0 < δ) : Finset ℂ :=
  (finite_window_zeros K hZ (W := window δ T) (isCompact_Icc.reProdIm isCompact_Icc)
    (window_avoids_pole hδ T)).toFinset

theorem mem_windowZeros {Z : ℂ → ℂ} (hZ : IsContinuation K Z) (δ T : ℝ) (hδ : 0 < δ) (s : ℂ) :
    s ∈ windowZeros K hZ δ T hδ ↔ s ∈ window δ T ∧ Z s = 0 := Set.Finite.mem_toFinset _

theorem mem_height_zero {Z : ℂ → ℂ} (hZ : IsContinuation K Z) (δ : ℝ) (hδ : 0 < δ) (s : ℂ) :
    s ∈ windowZeros K hZ δ 0 hδ ↔ (s.re ∈ Icc δ (1-δ) ∧ s.im = 0) ∧ Z s = 0 := by
  rw [mem_windowZeros]
  simp [window,mem_reProdIm]

/-- All finite height windows, with a margin inside the open strip. Unit weights
suffice. The positive-weight result above gives the same test with multiplicities. -/
def WindowCriterion {Z : ℂ → ℂ} (hZ : IsContinuation K Z) : Prop :=
  ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ T : ℝ, 0 ≤ T →
    reflectionEnergy ((windowZeros K hZ δ T hδ).image center) (fun _ => 1) = 0

theorem window_criterion_iff {Z : ℂ → ℂ} (hZ : IsContinuation K Z) :
    WindowCriterion K hZ ↔ ∀ s : ℂ, StripZero Z s → s.re = 1/2 := by
  constructor
  · intro hall s hs
    let δ := min s.re (1-s.re)
    have hδ : 0 < δ := lt_min hs.1 (sub_pos.mpr hs.2.1)
    have hsW : s ∈ window δ |s.im| := by
      refine ⟨⟨min_le_left _ _, ?_⟩, neg_abs_le _, le_abs_self _⟩
      have h := min_le_right s.re (1-s.re)
      dsimp only [δ]
      linarith
    have hzW := (mem_windowZeros K hZ δ |s.im| hδ s).mpr ⟨hsW,hs.2.2⟩
    have hx := (reflection_energy_zero_iff _ (fun _ => 1) (by simp)).mp
      (hall δ hδ |s.im| (abs_nonneg _)) (center s) (Finset.mem_image_of_mem _ hzW)
    simpa [center,sub_re,sub_eq_zero] using (Wells.reflection_fixed_iff _).mp hx
  · intro hall δ hδ T _hT
    apply (reflection_energy_zero_iff _ _ (by simp)).mpr
    intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hw,hz⟩ := (mem_windowZeros K hZ δ T hδ s).mp hs
    have hleft : δ ≤ s.re := hw.1.1
    have hright : s.re ≤ 1-δ := hw.1.2
    have hx := hall s ⟨lt_of_lt_of_le hδ hleft, by linarith, hz⟩
    exact (Wells.reflection_fixed_iff _).mpr (by simp [center,sub_re,hx])

theorem field_windows_iff_extendedRH :
    (∀ (Z : ℂ → ℂ) (hZ : IsContinuation K Z), WindowCriterion K hZ) ↔ ExtendedRH K := by
  constructor
  · intro h Z hZ
    exact (window_criterion_iff K hZ).mp (h Z hZ)
  · intro h Z hZ
    exact (window_criterion_iff K hZ).mpr (h Z hZ)

universe u

/-- One equivalence quantified over every number field, including height zero. -/
theorem all_number_fields_iff :
    (∀ (L : Type u) [Field L] [NumberField L], ∀ Z : ℂ → ℂ, IsContinuation L Z → RateCriterion Z) ↔
    (∀ (L : Type u) [Field L] [NumberField L], ExtendedRH L) := by
  constructor
  · intro hall L _ _
    exact (field_criterion_iff_extendedRH L).mp (hall L)
  · intro hall L _ _
    exact (field_criterion_iff_extendedRH L).mpr (hall L)

end Wells.FiveD4NumberFields
end

#print axioms Wells.DedekindGerms.continuation_unique
#print axioms Wells.DedekindGerms.one_le_re_at_two
#print axioms Wells.DedekindGerms.local_factor
#print axioms Wells.FiveD4ActualZeta.assembleSignedRoots_eq
#print axioms Wells.FiveD4NumberFields.direction_unit
#print axioms Wells.FiveD4NumberFields.field_rates
#print axioms Wells.FiveD4NumberFields.field_rates_equal_iff
#print axioms Wells.FiveD4NumberFields.radial_rates_off_center
#print axioms Wells.FiveD4NumberFields.completion_preserves_rates
#print axioms Wells.FiveD4NumberFields.central_zero_rates
#print axioms Wells.FiveD4NumberFields.real_off_center_gap
#print axioms Wells.FiveD4NumberFields.transverse_reflect
#print axioms Wells.FiveD4NumberFields.reflection_from_five_rates
#print axioms Wells.FiveD4NumberFields.recovers_original_sum
#print axioms Wells.FiveD4NumberFields.reflection_energy_zero_iff
#print axioms Wells.FiveD4NumberFields.rates_iff_reflection
#print axioms Wells.FiveD4NumberFields.field_criterion_iff_extendedRH
#print axioms Wells.FiveD4NumberFields.field_reflection_iff_extendedRH
#print axioms Wells.FiveD4NumberFields.mem_windowZeros
#print axioms Wells.FiveD4NumberFields.mem_height_zero
#print axioms Wells.FiveD4NumberFields.field_windows_iff_extendedRH
#print axioms Wells.FiveD4NumberFields.all_number_fields_iff
