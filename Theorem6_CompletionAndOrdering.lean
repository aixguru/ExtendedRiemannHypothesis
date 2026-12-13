module

public import Mathlib
public import Theorem6_ContributionOrdering

@[expose] public section

/-! # The equivalent rate assertion and the sign of the full contribution

These checks use the same signed current and the continuation of each field's
ideal series. A change of completion exposes the term in the current that is
independent of the local rate at a zero.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate
open Wells.Current Wells.DedekindGerms Wells.FiveD4NumberFields
open Wells.ForwardRateCheck Wells.ContributionOrdering

noncomputable section
namespace Wells.CompletionAndOrdering

/-- A nonvanishing analytic multiplier with the two symmetries of a completion. -/
def multiplier (c : ℝ) (s : ℂ) : ℂ := exp ((c:ℂ) * (s-1/2)^2)

def rescaled (c : ℝ) (F : ℂ → ℂ) (s : ℂ) : ℂ := multiplier c s * F s

theorem multiplier_ne_zero (c : ℝ) (s : ℂ) : multiplier c s ≠ 0 := exp_ne_zero _

theorem multiplier_symmetries (c : ℝ) (s : ℂ) :
    multiplier c (1-s) = multiplier c s ∧ multiplier c (conj s) = conj (multiplier c s) := by
  constructor
  · unfold multiplier
    congr 1
    ring
  · have hhalf : conj (1/2:ℂ) = 1/2 := by
      rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,conj_ofReal]
    simp only [multiplier,← exp_conj,map_mul,map_pow,map_sub,hhalf,conj_ofReal]

theorem same_zeros (c : ℝ) (F : ℂ → ℂ) (s : ℂ) : rescaled c F s = 0 ↔ F s = 0 := by
  simp [rescaled,mul_eq_zero,multiplier_ne_zero]

private theorem multiplier_derivative (c : ℝ) (s : ℂ) :
    HasDerivAt (multiplier c) (multiplier c s * ((2:ℂ) * (c:ℂ) * (s-1/2))) s := by
  have hd := ((((hasDerivAt_id s).sub_const (1/2:ℂ)).pow 2).const_mul (c:ℂ)).cexp
  change HasDerivAt (multiplier c) _ s at hd
  convert hd using 1
  simp only [multiplier,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

private theorem multiplier_analytic (c : ℝ) (s : ℂ) : AnalyticAt ℂ (multiplier c) s :=
  (show Differentiable ℂ (multiplier c) from fun u => (multiplier_derivative c u).differentiableAt).analyticAt s

/-- The added term in the logarithmic derivative away from a zero. -/
theorem rescaled_log_derivative {F : ℂ → ℂ} {s : ℂ} (hF : DifferentiableAt ℂ F s)
    (hne : F s ≠ 0) (c : ℝ) :
    deriv (rescaled c F) s / rescaled c F s = deriv F s / F s + (2:ℂ) * (c:ℂ) * (s-1/2) := by
  have hd := (multiplier_derivative c s).mul hF.hasDerivAt
  change HasDerivAt (fun u => multiplier c u * F u) _ s at hd
  change deriv (fun u => multiplier c u * F u) s / (multiplier c s * F s) = _
  rw [hd.deriv]
  field_simp [multiplier_ne_zero c s,hne] <;> ring

def currentPerAmplitude (F : ℂ → ℂ) (s : ℂ) : ℝ := outward F s / (4 * normSq (F s))

private theorem currentPerAmplitude_eq {F : ℂ → ℂ} {s : ℂ} (hne : F s ≠ 0) :
    currentPerAmplitude F s = (s.re-1/2) * (deriv F s / F s).re := by
  rw [currentPerAmplitude,outward,current,current_from_log_derivative _ _ hne]
  field_simp [(normSq_pos.mpr hne).ne'] <;> ring

/-- At every nonzero input the normalized current gains 2c times the squared
horizontal displacement. This is an exact identity for the full function. -/
theorem change_in_outward_current {F : ℂ → ℂ} {s : ℂ} (hF : DifferentiableAt ℂ F s)
    (hne : F s ≠ 0) (c : ℝ) : currentPerAmplitude (rescaled c F) s =
      currentPerAmplitude F s + 2*c*(s.re-1/2)^2 := by
  have hcn : rescaled c F s ≠ 0 := fun h => hne ((same_zeros c F s).mp h)
  rw [currentPerAmplitude_eq hcn,currentPerAmplitude_eq hne,rescaled_log_derivative hF hne]
  have hh : (s-(1/2:ℂ)).re = s.re-1/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,sub_re,ofReal_re]
  have htwo : (2:ℂ)*(c:ℂ) = ((2*c:ℝ):ℂ) := by rw [ofReal_mul,ofReal_ofNat]
  rw [add_re,htwo,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hh]
  ring

theorem prescribed_current {F : ℂ → ℂ} {s : ℂ} (hF : DifferentiableAt ℂ F s)
    (hne : F s ≠ 0) (hx : s.re ≠ 1/2) (a : ℝ) :
    ∃ c : ℝ, currentPerAmplitude (rescaled c F) s = a := by
  refine ⟨(a-currentPerAmplitude F s) / (2*(s.re-1/2)^2),?_⟩
  rw [change_in_outward_current hF hne]
  have hd : 2*(s.re-1/2)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hx))
  calc
    _ = currentPerAmplitude F s + ((a-currentPerAmplitude F s) / (2*(s.re-1/2)^2)) *
      (2*(s.re-1/2)^2) := by ring
    _ = a := by rw [div_mul_cancel₀ _ hd]; ring

private theorem current_signs_at_right {F : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ F s)
    (hn : F s ≠ 0) (hl : 1/2 < s.re) : ∃ c d : ℝ,
      outward (rescaled c F) s < 0 ∧ 0 < outward (rescaled d F) s := by
  obtain ⟨c,hneg⟩ := prescribed_current hf hn hl.ne' (-1)
  obtain ⟨d,hpos⟩ := prescribed_current hf hn hl.ne' 1
  have hfactor (k : ℝ) : 0 < 4 * normSq (rescaled k F s) :=
    mul_pos (by norm_num) (normSq_pos.mpr (fun e => hn ((same_zeros k F s).mp e)))
  have hnc : currentPerAmplitude (rescaled c F) s < 0 := by rw [hneg]; norm_num
  have hpc : 0 < currentPerAmplitude (rescaled d F) s := by rw [hpos]; norm_num
  exact ⟨c,d,by simpa only [zero_mul] using (div_lt_iff₀ (hfactor c)).mp hnc,
    by simpa only [zero_mul] using (lt_div_iff₀ (hfactor d)).mp hpc⟩

/-- The two opposite signs mean that opposite phases receive the larger
normalized share. The input here is fixed at 3/4 + i for the actual ξ. -/
theorem xi_share_order_at_three_quarters_plus_i :
    let s := rationalPoint (3/4,1)
    ∃ c d : ℝ,
      (phaseShares (rescaled c xi s) (deriv (rescaled c xi) s)).1 < 1/2 ∧
      1/2 < (phaseShares (rescaled d xi s) (deriv (rescaled d xi) s)).1 := by
  let s := rationalPoint (3/4,1)
  have hl : 1/2 < s.re := by norm_num [s,rationalPoint]
  have hs : s.re ∈ Icc 0 1 := by norm_num [s,rationalPoint,mem_Icc]
  have hy : |s.im| ≤ 6 := by norm_num [s,rationalPoint]
  have hn := Wells.XiReflection.xi_ne_zero_of_height_six s hs hy
  have hxi : DifferentiableAt ℂ xi s := by
    unfold xi
    exact ((differentiableAt_const (1:ℂ)).add ((differentiableAt_id.mul (differentiableAt_id.sub_const (1:ℂ))).mul
      (differentiable_completedZeta₀ s))).div_const 2
  obtain ⟨c,d,hc,hd⟩ := current_signs_at_right hxi hn hl
  have hcontrastNeg : contrast (rescaled c xi) s < 0 := by
    have hneg := negative_current_gives_negative_oriented_contrast hc
    by_contra! hm
    exact (not_le_of_gt hneg) (mul_nonneg (sub_nonneg.mpr hl.le) hm)
  have hcontrastPos : 0 < contrast (rescaled d xi) s := by
    rw [outward_from_shares,mul_right_comm] at hd
    have htotal : 0 ≤ normSq (rescaled d xi s + deriv (rescaled d xi) s) +
        normSq (rescaled d xi s - deriv (rescaled d xi) s) := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hd htotal) (sub_nonneg.mpr hl.le)
  refine ⟨c,d,?_,?_⟩
  · change (phaseShares (rescaled c xi s) (deriv (rescaled c xi) s)).1 < 1/2
    simp only [contrast] at hcontrastNeg
    linarith [phase_shares_sum (rescaled c xi s) (deriv (rescaled c xi) s)]
  · change 1/2 < (phaseShares (rescaled d xi s) (deriv (rescaled d xi) s)).1
    simp only [contrast] at hcontrastPos
    linarith [phase_shares_sum (rescaled d xi s) (deriv (rescaled d xi) s)]

variable (K : Type*) [Field K] [NumberField K]

/-- Changing the completion leaves the two radial rates at every actual zero
exactly as they were for the field's zeta function. -/
theorem unchanged_zero_rates {Z G : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) (hG : AnalyticAt ℂ G s) (hn : G s ≠ 0) (c : ℝ) :
    rates (rescaled c (fun u => G u * Z u)) s = rates Z s := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hs
  have ha : AnalyticAt ℂ (fun u => multiplier c u * G u) s := (multiplier_analytic c s).mul hG
  have he : rescaled c (fun u => G u * Z u) = fun u => (multiplier c u * G u) * Z u := by
    funext u
    simp only [rescaled,mul_assoc]
  rw [he]
  exact completion_preserves_rates (multiplicity_pos K hZ hs hz) hB hb hf ha
    (mul_ne_zero (multiplier_ne_zero _ _) hn)

/-- The local two-probe assertion at every strip zero is equivalent to ERH for K. -/
theorem local_contribution_iff_extendedRH :
    (∀ (Z : ℂ → ℂ), IsContinuation K Z → ∀ (G : ℂ → ℂ),
      (∀ s ∈ strip, AnalyticAt ℂ G s ∧ G s ≠ 0) → ∀ s, StripZero Z s →
      ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      0 ≤ orientedContrast (fun u => G u * Z u) (s-(h:ℂ)) ∧
      0 ≤ orientedContrast (fun u => G u * Z u) (s+(h:ℂ))) ↔ ExtendedRH K := by
  constructor
  · intro h Z hZ s hz
    have hs : s ≠ 1 := fun e => (ne_of_lt hz.2.1) (by simp [e])
    have hp : ∀ u : ℂ, u ∈ strip → AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) u ∧ (1:ℂ) ≠ 0 :=
      fun _ _ => ⟨analyticAt_const,one_ne_zero⟩
    have he := (shrinking_probes_iff_radial_rates K hZ hs hz.2.2 (hp s ⟨hz.1,hz.2.1⟩).1 one_ne_zero).mp
      (h Z hZ (fun _ => 1) hp s hz)
    exact (field_rates_equal_iff K hZ hs hz.2.2).mp he
  · intro h Z hZ G hg s hz
    have hs : s ≠ 1 := fun e => (ne_of_lt hz.2.1) (by simp [e])
    have ha := hg s ⟨hz.1,hz.2.1⟩
    exact (shrinking_probes_iff_radial_rates K hZ hs hz.2.2 ha.1 ha.2).mpr
      ((field_rates_equal_iff K hZ hs hz.2.2).mpr (h Z hZ s hz))

private theorem rational_nonzero_input {Z : ℂ → ℂ} (hZ : IsContinuation K Z) :
    ∃ a b : ℚ, 1/2 < a ∧ a < 1 ∧ 0 < b ∧ Z (rationalPoint (a,b)) ≠ 0 := by
  let W : Set ℂ := {s | 1/2 < s.re ∧ s.re < 1 ∧ 0 < s.im}
  have hw : IsOpen W := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im))
  let u₀ : ℂ := ⟨3/4,1⟩
  have hu₀ : u₀ ∈ W := by norm_num [u₀,W]
  have h₀ : u₀ ≠ 1 := by intro h; have he := congrArg re h; norm_num [u₀] at he
  have hex : ∃ u ∈ W, Z u ≠ 0 := by
    by_contra! h
    have hm : ∀ᶠ u in 𝓝 u₀, u ∈ W := hw.mem_nhds hu₀
    exact nonzero_germ K hZ h₀ (hm.mono h)
  obtain ⟨u,hu,hnu⟩ := hex
  have hlt : u.re < 1 := hu.2.1
  have hpu : u ≠ 1 := fun e => (ne_of_lt hlt) (by simp [e])
  have hcont := (hZ.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds hpu)).continuousAt
  have hw' : ∀ᶠ v in 𝓝 u, v ∈ W := hw.mem_nhds hu
  have hnear : {v | v ∈ W ∧ Z v ≠ 0} ∈ 𝓝 u :=
    hw'.and (hcont.eventually (isOpen_compl_singleton.mem_nhds hnu))
  have hd : Dense (range rationalPoint) := equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ)))
    equivRealProdCLM.symm.continuous
  obtain ⟨_,⟨⟨a,b⟩,rfl⟩,hab,hnb⟩ := hd.inter_nhds_nonempty hnear
  change (1:ℝ)/2 < (a:ℝ) ∧ (a:ℝ) < 1 ∧ 0 < (b:ℝ) at hab
  have ha : ((1/2:ℚ):ℝ) < (a:ℝ) := by simpa using hab.1
  exact ⟨a,b,Rat.cast_lt.mp ha,by exact_mod_cast hab.2.1,by exact_mod_cast hab.2.2,hnb⟩

/-- At one and the same positive rational test point of each field's true
series, two analytic completions give opposite signed currents. -/
theorem opposite_order_at_a_rational_input {Z G : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hg : ∀ s ∈ strip, AnalyticAt ℂ G s ∧ G s ≠ 0) :
    ∃ a b : ℚ, 1/2 < a ∧ a < 1 ∧ 0 < b ∧ ∃ c d : ℝ,
      outward (rescaled c (fun u => G u * Z u)) (rationalPoint (a,b)) < 0 ∧
      0 < outward (rescaled d (fun u => G u * Z u)) (rationalPoint (a,b)) := by
  obtain ⟨a,b,ha,hb,hc,hz⟩ := rational_nonzero_input K hZ
  let s := rationalPoint (a,b)
  have hl : (1:ℝ)/2 < s.re := by
    change (1:ℝ)/2 < (a:ℝ)
    simpa using (Rat.cast_lt.mpr ha : ((1/2:ℚ):ℝ) < (a:ℝ))
  have hr : s.re < 1 := by change (a:ℝ) < 1; exact_mod_cast hb
  have hs : s ∈ strip := ⟨lt_trans (by norm_num) hl,hr⟩
  have hp : s ≠ 1 := fun e => hr.ne (by simp [e])
  let F := fun u => G u * Z u
  have hf : DifferentiableAt ℂ F s := (hg s hs).1.differentiableAt.mul
    (hZ.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds hp))
  have hn : F s ≠ 0 := mul_ne_zero (hg s hs).2 hz
  exact ⟨a,b,ha,hb,hc,current_signs_at_right hf hn hl⟩

end Wells.CompletionAndOrdering
end

#print axioms Wells.CompletionAndOrdering.multiplier_symmetries
#print axioms Wells.CompletionAndOrdering.same_zeros
#print axioms Wells.CompletionAndOrdering.change_in_outward_current
#print axioms Wells.CompletionAndOrdering.unchanged_zero_rates
#print axioms Wells.CompletionAndOrdering.local_contribution_iff_extendedRH
#print axioms Wells.CompletionAndOrdering.opposite_order_at_a_rational_input
#print axioms Wells.CompletionAndOrdering.xi_share_order_at_three_quarters_plus_i
