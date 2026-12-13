module

public import Mathlib
public import Theorem6_ForwardRateCheck

@[expose] public section

/-! # The two contributions at either side of one zero

The same-height probes use the signed Price–Edge contrast read from the five
sections. The arithmetic function is the continuation of the ideal series of K.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate
open Wells.Current Wells.FullView Wells.DedekindGerms Wells.FiveD4ActualZeta
open Wells.FiveD4NumberFields Wells.ForwardRateCheck

noncomputable section
namespace Wells.ContributionOrdering

/-- The signed contrast of the two actual normalized route energies, continuously
reduced at a multiple zero. -/
def contrast (F : ℂ → ℂ) (s : ℂ) : ℝ :=
  let c := phaseShares (F s) (deriv F s)
  c.1 - c.2

private theorem observe_contrast (P : Wells.SphericalObserver.Space) :
    observe (vec 0 0 1) P = P 2 := by
  simp [observe,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm,mul_comm]

private theorem contrast_axis (F : ℂ → ℂ) (s : ℂ) :
    contrast F s = (stateOf (F s) (deriv F s)) 2 := by
  simp only [contrast, phaseShares, observe_contrast]
  ring

/-- The unweighted signed difference of the two assembled root readings is twice
the phase-2 minus phase-6 contribution. This holds at every input. -/
theorem five_roots_read_contributions (F : ℂ → ℂ) (s : ℂ) :
    let r := assembleSignedRoots (coordinates F s)
    r.1 - r.2 = 2 * contrast F s := by
  rw [assembleSignedRoots_eq,contrast_axis]
  change (_ + (stateOf (F s) (deriv F s)) 2) - (_ - (stateOf (F s) (deriv F s)) 2) = _
  ring

/-- At every depth the reciprocal transfer carries exactly the signed contrast
of the corresponding seed lane, and preserves the original local total. -/
theorem transferred_contrast (cycle : Equiv.Perm (Fin 3)) (seed : LaneState) (n : ℕ) (i : Fin 3) :
    let output := atStep cycle seed n i
    let src := seed (cycle^[n] i)
    output.1 + output.2 = (seed i).1 + (seed i).2 ∧ output.1 - output.2 = src.1 - src.2 := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := reciprocal_sum_and_difference cycle (atStep cycle seed n) i
    exact ⟨h.1.trans (ih i).1, h.2.trans (ih (cycle i)).2⟩

/-- The outward current equals the phase-share difference times the total energy and the centered abscissa. -/
theorem outward_from_shares (F : ℂ → ℂ) (s : ℂ) :
    outward F s = (s.re - 1/2) *
      (normSq (F s + deriv F s) + normSq (F s - deriv F s)) * contrast F s := by
  let a := normSq (F s + deriv F s)
  let b := normSq (F s - deriv F s)
  have ha : 0 ≤ a := normSq_nonneg _
  have hb : 0 ≤ b := normSq_nonneg _
  change (s.re - 1/2) * (a-b) = (s.re - 1/2) * (a+b) * contrast F s
  by_cases h : 0 < a+b
  · rw [contrast,phase_shares_are_energy_ratios _ _ h]
    change _ = _ * (a+b) * (a/(a+b)-b/(a+b))
    field_simp [h.ne'] <;> ring
  · have haz : a = 0 := by linarith
    have hbz : b = 0 := by linarith
    simp [haz,hbz]

def orientedContrast (F : ℂ → ℂ) (s : ℂ) := (s.re-1/2) * contrast F s

theorem negative_current_gives_negative_oriented_contrast {F : ℂ → ℂ} {s : ℂ} (h : outward F s < 0) :
    orientedContrast F s < 0 := by
  have htotal : 0 ≤ normSq (F s + deriv F s) + normSq (F s - deriv F s) :=
    add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  rw [outward_from_shares,mul_right_comm] at h
  by_contra! hx
  exact (not_lt_of_ge (mul_nonneg hx htotal)) h

/-- Earlier declaration name for the sign of the oriented phase-share difference. -/
alias negative_current_gives_negative_contribution := negative_current_gives_negative_oriented_contrast

/-- The exact Riemann head and analytic tail recover the same normalized
contrast at every depth, throughout the strip. -/
theorem full_contribution_at_every_depth (N : ℕ) (q : ℂ)
    (hl : 0 < ((1/2:ℂ)+q).re) (hr : ((1/2:ℂ)+q).re < 1) :
    contrast (Wells.D4ActualZeta.completedState N) q = contrast centeredXi q := by
  have hrq : ContinuousAt (fun w : ℂ => ((1/2:ℂ)+w).re) q := by fun_prop
  have hf : Wells.D4ActualZeta.completedState N =ᶠ[𝓝 q] centeredXi := by
    filter_upwards [hrq.eventually (eventually_gt_nhds hl),hrq.eventually (eventually_lt_nhds hr)] with w h₁ h₂
    exact Wells.D4ActualZeta.completedState_eq_xi N w h₁ h₂
  simp only [contrast,hf.self_of_nhds,hf.deriv.self_of_nhds]

theorem contrast_at_zero {F : ℂ → ℂ} {s : ℂ} (h : F s = 0) : contrast F s = 0 := by
  simp [contrast,phase_shares_at_zero h]

theorem equal_shares_of_zero_current {F : ℂ → ℂ} {s : ℂ} (h : current F s = 0) :
    phaseShares (F s) (deriv F s) = (1/2,1/2) := by
  let a := normSq (F s + deriv F s)
  let b := normSq (F s - deriv F s)
  change a-b = 0 at h
  have hab := sub_eq_zero.mp h
  by_cases hp : 0 < a+b
  · rw [phase_shares_are_energy_ratios _ _ hp]
    change (a/(a+b),b/(a+b)) = (1/2,1/2)
    rw [hab] at hp ⊢
    have hb : b ≠ 0 := by linarith only [hp]
    apply Prod.ext <;> dsimp only <;> field_simp [hp.ne', hb] <;> ring
  · have h₁ : a = 0 := by linarith [show 0 ≤ a from normSq_nonneg _]
    have h₂ : b = 0 := hab.symm.trans h₁
    have ha := normSq_eq_zero.mp h₁
    have hb := normSq_eq_zero.mp h₂
    apply phase_shares_at_zero
    linear_combination (ha + hb) / 2

variable (K : Type*) [Field K] [NumberField K]

private theorem completed_factor {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B s ∧ B s ≠ 0 ∧ (fun u => G u * Z u) =ᶠ[𝓝 s]
      fun u => (u-s)^(multiplicity K hZ s hs) * B u := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hs
  refine ⟨fun u => G u * B u, hg.mul hB, mul_ne_zero hg0 hb, ?_⟩
  filter_upwards [hf] with u hu
  rw [hu]
  ring

/-- At a zero of order m the normalized contrast increases horizontally at 2/m. -/
theorem horizontal_contribution_derivative {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) :
    HasDerivAt (fun h : ℝ => contrast (fun u => G u * Z u) (s + (h:ℂ)))
      (2 / (multiplicity K hZ s hs : ℝ)) 0 := by
  obtain ⟨B,hB,hb,hf⟩ := completed_factor K hZ hs hg hg0
  have h := projected_velocity_of_factor (multiplicity_pos K hZ hs hz) hB hb hf (1:ℂ) 0 0 1
  simpa only [contrast_axis,observe_contrast,mul_one,zero_mul,zero_add,one_re,one_mul] using h

/-- At every actual zero the phase-2 share is strictly larger immediately to
its right and the phase-6 share is strictly larger immediately to its left. -/
theorem phase_order_on_two_sides {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      contrast (fun u => G u * Z u) (s - (h:ℂ)) < 0 ∧
      0 < contrast (fun u => G u * Z u) (s + (h:ℂ)) := by
  let F := fun u => G u * Z u
  have hzero : contrast F s = 0 := contrast_at_zero (by simp [F,hz])
  have hd := horizontal_contribution_derivative K hZ hs hz hg hg0
  change HasDerivAt (fun h : ℝ => contrast F (s + (h:ℂ))) _ 0 at hd
  have hquot : Tendsto (fun h : ℝ => h⁻¹ * contrast F (s + (h:ℂ))) (𝓝[≠] 0)
      (𝓝 (2 / (multiplicity K hZ s hs : ℝ))) := by
    simpa only [zero_add,ofReal_zero,add_zero,
      hzero,sub_zero,smul_eq_mul] using hd.tendsto_slope_zero
  have hm : 0 < (multiplicity K hZ s hs : ℝ) := by exact_mod_cast multiplicity_pos K hZ hs hz
  have hev := hquot.eventually (eventually_gt_nhds (div_pos (by norm_num : (0:ℝ) < 2) hm))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ,hδ,H⟩ := hev
  refine ⟨δ,hδ,?_⟩
  intro h hpos hsmall
  have plus := H (by simpa [Real.dist_eq,abs_of_pos hpos] using hsmall : dist h 0 < δ) hpos.ne'
  have minus := H (by simpa [Real.dist_eq,abs_of_pos hpos] using hsmall : dist (-h) 0 < δ) (neg_ne_zero.mpr hpos.ne')
  have hneg : (-h)⁻¹ ≤ 0 := by rw [inv_neg]; exact neg_nonpos.mpr (inv_nonneg.mpr hpos.le)
  have left : contrast F (s + ((-h:ℝ):ℂ)) < 0 := neg_of_mul_pos_right minus hneg
  exact ⟨by simpa [sub_eq_add_neg] using left,(mul_pos_iff_of_pos_left (inv_pos.mpr hpos)).mp plus⟩

/-- Both probes have nonnegative oriented phase-share differences precisely when
the interval between their real parts contains one half. -/
theorem two_probes_enclose_half {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) :
    let F := fun u => G u * Z u
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ((0 ≤ orientedContrast F (s-(h:ℂ)) ∧ 0 ≤ orientedContrast F (s+(h:ℂ))) ↔ |s.re-1/2| ≤ h) := by
  obtain ⟨δ,hδ,H⟩ := phase_order_on_two_sides K hZ hs hz hg hg0
  refine ⟨δ,hδ,?_⟩
  intro h hp hd
  obtain ⟨hl,hr⟩ := H h hp hd
  have ihn (a b : ℝ) (hn : b < 0) : 0 ≤ a*b ↔ a ≤ 0 :=
    ⟨fun h => nonpos_of_mul_nonneg_left h hn, fun h => mul_nonneg_of_nonpos_of_nonpos h hn.le⟩
  rw [orientedContrast,orientedContrast,ihn _ _ hl,mul_nonneg_iff_left_nonneg_of_pos hr,
    sub_re,add_re,ofReal_re,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Checking the signs of the oriented phase-share differences along arbitrarily short horizontal
probes is equivalent to equality of the two radial rates at that same zero. -/
theorem shrinking_probes_iff_radial_rates {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hg : AnalyticAt ℂ G s) (hg0 : G s ≠ 0) :
    let F := fun u => G u * Z u
    (∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      0 ≤ orientedContrast F (s-(h:ℂ)) ∧ 0 ≤ orientedContrast F (s+(h:ℂ))) ↔
      (rates Z s).1 = (rates Z s).2 := by
  dsimp only
  rw [field_rates_equal_iff K hZ hs hz]
  obtain ⟨δ,hδ,H⟩ := two_probes_enclose_half K hZ hs hz hg hg0
  constructor
  · intro Hsmall
    by_contra hx
    have hdist := abs_pos.mpr (sub_ne_zero.mpr hx)
    obtain ⟨h,hp,hd,hh⟩ := Hsmall _ (lt_min hδ hdist)
    exact (not_lt_of_ge ((H h hp (lt_of_lt_of_le hd (min_le_left _ _))).mp hh)) (lt_of_lt_of_le hd (min_le_right _ _))
  · intro hx ε hε
    obtain ⟨h,hp,hd⟩ := exists_between (lt_min hδ hε)
    refine ⟨h,hp,lt_of_lt_of_le hd (min_le_right _ _),(H h hp (lt_of_lt_of_le hd (min_le_left _ _))).mpr ?_⟩
    simpa [hx] using hp.le

end Wells.ContributionOrdering
end

#print axioms Wells.ContributionOrdering.five_roots_read_contributions
#print axioms Wells.ContributionOrdering.transferred_contrast
#print axioms Wells.ContributionOrdering.outward_from_shares
#print axioms Wells.ContributionOrdering.negative_current_gives_negative_contribution
#print axioms Wells.ContributionOrdering.negative_current_gives_negative_oriented_contrast
#print axioms Wells.ContributionOrdering.equal_shares_of_zero_current
#print axioms Wells.ContributionOrdering.full_contribution_at_every_depth
#print axioms Wells.ContributionOrdering.horizontal_contribution_derivative
#print axioms Wells.ContributionOrdering.phase_order_on_two_sides
#print axioms Wells.ContributionOrdering.two_probes_enclose_half
#print axioms Wells.ContributionOrdering.shrinking_probes_iff_radial_rates
