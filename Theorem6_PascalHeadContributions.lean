module

public import Mathlib
public import Theorem6_ContributionOrdering

@[expose] public section

/-! # Contribution ordering of the first two completed Pascal–Hasse heads

This file uses equations (16), (20), and (21), with the same completion for
both heads. The test ordinate is the positive rational number 4.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate BigOperators
open Wells.Current Wells.HeightShift Wells.D4ActualZeta Wells.ForwardRateCheck

noncomputable section
namespace Wells.PascalHeadContributions

/-- The finite head in the s coordinate of (21). -/
def head (N : ℕ) (s : ℂ) : ℂ := completionFactor s * ∑ n ∈ Finset.range N, row n s

private def wave (s : ℂ) : ℂ := exp (-(Real.log 2 : ℂ) * s)
private def raw (c : ℝ) (s : ℂ) : ℂ := ((c:ℂ) - wave s) / 4
/-- The specified point on the critical line at rational height 4. -/
def mid : ℂ := ⟨1/2,4⟩

private theorem mode_one_eq_wave (s : ℂ) : mode 1 s = wave s := by
  have hlog : log (2:ℂ) = (Real.log 2 : ℂ) := by
    simpa only [ofReal_ofNat] using (ofReal_log (by norm_num : (0:ℝ) ≤ 2)).symm
  unfold mode wave
  norm_num only [Nat.cast_one,one_add_one_eq_two]
  rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0), hlog]
  congr 1
  ring

private theorem head_one_eq : head 1 = fun s => completionFactor s * (1/2) := by
  funext s
  simp [head,row,mode]

private theorem head_two_eq : head 2 = fun s => completionFactor s * raw 3 s := by
  funext s
  have h0 : row 0 s = 1 / 2 := by simp [row,mode]
  rw [head,Finset.sum_range_succ,Finset.sum_range_one,h0,row1,mode_one_eq_wave]
  unfold raw
  push_cast
  ring

private theorem wave_derivative (s : ℂ) : HasDerivAt wave (-(Real.log 2:ℂ) * wave s) s := by
  unfold wave
  have h := (((hasDerivAt_id s).const_mul (-(Real.log 2:ℂ)))).cexp
  simpa only [id_eq,mul_one,one_mul,mul_comm] using h

private theorem raw_derivative (c : ℝ) (s : ℂ) :
    HasDerivAt (raw c) ((Real.log 2:ℂ) * wave s / 4) s := by
  change HasDerivAt (fun u : ℂ => ((c:ℂ) - wave u) / 4) _ s
  simpa using (((wave_derivative s).const_sub (c:ℂ)).div_const 4)

private theorem raw_current (c : ℝ) (s : ℂ) :
    current (raw c) s = Real.log 2 / 4 * (c * (wave s).re - normSq (wave s)) := by
  rw [current,equation_12,(raw_derivative c s).deriv]
  simp only [raw,mul_re,mul_im,conj_re,conj_im,div_ofNat_re,div_ofNat_im,
    sub_re,sub_im,ofReal_re,ofReal_im,normSq_apply]
  ring

/-- This is a strict sign statement at an exact rational height. -/
private theorem raw_current_negative (c : ℝ) (hc : 0 ≤ c) (s : ℂ) (hy : s.im = 4) :
    current (raw c) s < 0 := by
  have hc₁ : Real.pi / 2 ≤ 4 * Real.log 2 := by linarith [Real.pi_lt_four,Real.log_two_gt_d9]
  have hc₂ : 4 * Real.log 2 ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_gt_three,Real.log_two_lt_d9]
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hc₁ hc₂
  have hre : (wave s).re ≤ 0 := by
    rw [wave,exp_re]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have he : (-(Real.log 2:ℂ)*s).im = -(4*Real.log 2) := by
      rw [mul_im,neg_re,neg_im,ofReal_re,ofReal_im,hy]
      ring
    rw [he,Real.cos_neg]
    exact hcos
  have hnorm : 0 < normSq (wave s) := normSq_pos.mpr (exp_ne_zero _)
  rw [raw_current]
  exact mul_neg_of_pos_of_neg (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc hre) hnorm))

/-- All interference terms are retained when value and derivative are added. -/
theorem head_tail_interference (a b da db : ℂ) :
    routeCurrent (a+b) (da+db) = routeCurrent a da + routeCurrent b db +
      4 * (da*conj b + db*conj a).re := by
  simp only [equation_12,map_add,mul_add,add_mul,add_re]
  ring

def total (s : ℂ) := centeredXi (s-1/2)
def retainedTail (N : ℕ) (s : ℂ) := completionFactor s * Wells.HasseTail.tail N s

theorem head_and_true_tail (N : ℕ) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    head N s + retainedTail N s = total s := by
  have hs : (1/2:ℂ)+(s-1/2) = s := by ring
  have h := completedState_eq_xi N (s-1/2) (by rwa [hs]) (by rwa [hs])
  simpa only [completedState,hs,mul_add,head,retainedTail,total] using h

theorem total_analytic (s : ℂ) : AnalyticAt ℂ total s :=
  (xi_analytic (s-1/2) (mem_univ _)).comp (f := fun u : ℂ => u-1/2) (analyticAt_id.sub analyticAt_const)

private theorem total_mid_current : current total mid = 0 := by
  let q := mid-1/2
  have hm : Wells.SphericalObserver.mirror q = q := by
    apply Complex.ext <;> norm_num [Wells.SphericalObserver.mirror,q,mid,sub_re,sub_im]
  have h := Wells.SphericalObserver.mirror_current q
  rw [hm] at h
  have hz : current centeredXi q = 0 := by linarith
  have ht := ((xi_analytic q (mem_univ _)).differentiableAt.hasDerivAt).comp mid
    ((hasDerivAt_id mid).sub_const (1/2:ℂ))
  have hd : HasDerivAt total (deriv centeredXi q) mid := by
    change HasDerivAt (fun u : ℂ => centeredXi (u-1/2)) (deriv centeredXi q) mid
    simpa [q,Function.comp_def] using ht
  change routeCurrent (centeredXi q) (deriv total mid) = 0
  rw [hd.deriv]
  exact hz

/-- The full, reduced Price and Edge contributions at the same input. -/
theorem full_balance_at_height_four : Wells.ForwardRateCheck.phaseShares (total mid) (deriv total mid) = (1/2,1/2) :=
  Wells.ContributionOrdering.equal_shares_of_zero_current total_mid_current

def mixed (N : ℕ) (s : ℂ) := 4 * (deriv (head N) s * conj (retainedTail N s) +
  deriv (retainedTail N) s * conj (head N s)).re

/-- An exact decomposition through the arithmetic tail at the stated input. -/
private theorem total_decomposition_of_analytic (N : ℕ) {s : ℂ} (hleft : 0 < s.re) (hright : s.re < 1)
    (ha : AnalyticAt ℂ (head N) s) :
    current total s = current (head N) s + current (retainedTail N) s + mixed N s := by
  have he : retainedTail N =ᶠ[𝓝 s] fun u => total u - head N u := by
    filter_upwards [continuous_re.continuousAt.eventually (eventually_gt_nhds hleft),
      continuous_re.continuousAt.eventually (eventually_lt_nhds hright)] with u hl hr
    rw [← head_and_true_tail N hl hr]
    ring
  have hv := head_and_true_tail N hleft hright
  have hd := he.deriv.self_of_nhds.trans
    (((total_analytic s).differentiableAt.hasDerivAt.sub ha.differentiableAt.hasDerivAt).deriv)
  have hsum : deriv (head N) s + deriv (retainedTail N) s = deriv total s := by rw [hd]; ring
  change routeCurrent (total s) (deriv total s) = _
  rw [← hv,← hsum,head_tail_interference]
  rfl

private theorem product_current {A B : ℂ → ℂ} {s : ℂ}
    (hA : DifferentiableAt ℂ A s) (hB : DifferentiableAt ℂ B s) :
    current (fun u => A u * B u) s = normSq (B s) * current A s + normSq (A s) * current B s := by
  have hd := hA.hasDerivAt.mul hB.hasDerivAt
  change HasDerivAt (fun u : ℂ => A u * B u) _ s at hd
  simp only [current,equation_12,hd.deriv,map_mul,
    mul_re,mul_im,add_re,add_im,conj_re,conj_im,normSq_apply]
  ring

theorem completion_on_strip {s : ℂ} (hleft : 0 < s.re) (hright : s.re < 1) :
    AnalyticAt ℂ completionFactor s ∧ completionFactor s ≠ 0 := by
  have hE : etaFactor s ≠ 0 := by
    intro h
    have he : (2:ℂ) ^ (1-s) = 1 := (sub_eq_zero.mp h).symm
    have hn := norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (1-s)
    rw [ofReal_ofNat,he,norm_one] at hn
    exact (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (show 0 < (1-s).re from sub_pos.mpr hright)).ne hn
  have hG : Gammaℝ s ≠ 0 := by
    intro hz
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hz
    rw [hn] at hleft
    simp [mul_re] at hleft
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGa : AnalyticAt ℂ Gammaℝ s := by
    have hh := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hG)
    change AnalyticAt ℂ (fun z => ((Gammaℝ z)⁻¹)⁻¹) s at hh
    simpa only [inv_inv] using hh
  have hEa : Differentiable ℂ etaFactor := fun u => (differentiableAt_const (1:ℂ)).sub
    (((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
  have h0 : s ≠ 0 := by intro h; rw [h,zero_re] at hleft; exact (lt_irrefl 0) hleft
  have h1 : s-1 ≠ 0 := sub_ne_zero.mpr (fun he => hright.ne (by simp [he]))
  exact ⟨((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hGa).div
    (analyticAt_const.mul (hEa.analyticAt s)) (mul_ne_zero (by norm_num) hE),
    div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hG) (mul_ne_zero (by norm_num) hE)⟩

private theorem hL : AnalyticAt ℂ completionFactor mid ∧ completionFactor mid ≠ 0 :=
  completion_on_strip (by norm_num [mid]) (by norm_num [mid])

theorem head_analytic (N : ℕ) {s : ℂ} (hleft : 0 < s.re) (hright : s.re < 1) : AnalyticAt ℂ (head N) s := by
  have hm (k : ℕ) : Differentiable ℂ (mode k) := by
    have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    exact fun z => differentiableAt_id.neg.const_cpow (Or.inl hk)
  have hr (n : ℕ) : AnalyticAt ℂ (row n) s := by
    let summand (k : ℕ) (z : ℂ) := (-1:ℂ)^k * (n.choose k:ℂ) * mode k z
    have hf := (Finset.range (n+1)).analyticAt_sum (f := fun k z =>
      (-1:ℂ)^k * (n.choose k:ℂ) * mode k z) (c := s) (fun k _ => analyticAt_const.mul ((hm k).analyticAt s))
    have hrow : row n = (∑ k ∈ Finset.range (n+1), summand k) / (fun _ : ℂ => (2:ℂ)^(n+1)) := by
      funext z
      simp only [row,Pi.div_apply,Finset.sum_apply,summand]
    rw [hrow]
    exact hf.div analyticAt_const (pow_ne_zero (n+1) (by norm_num : (2:ℂ) ≠ 0))
  have hhead : head N = completionFactor * (∑ n ∈ Finset.range N, row n) := by
    funext z
    simp only [head,Pi.mul_apply,Finset.sum_apply]
  rw [hhead]
  exact (completion_on_strip hleft hright).1.mul ((Finset.range N).analyticAt_sum (f := row) (fun n _ => hr n))

/-- The signed currents of the head and true tail add with their mixed products at
every input in the open strip, at every Pascal–Hasse depth. -/
theorem full_current_at_every_depth (N : ℕ) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    current total s = current (head N) s + current (retainedTail N) s + mixed N s :=
  total_decomposition_of_analytic N hl hr (head_analytic N hl hr)

/-- Exact threshold for the tail and both mixed products to give outward
ordering at the given input. -/
theorem outward_iff_tail_and_mixed (N : ℕ) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    0 ≤ outward total s ↔ -(s.re-1/2) * current (head N) s ≤
      (s.re-1/2) * (current (retainedTail N) s + mixed N s) := by
  rw [outward,full_current_at_every_depth N hl hr]
  ring_nf
  constructor <;> intro h <;> linarith

private theorem analytic_heads : AnalyticAt ℂ (head 1) mid ∧ AnalyticAt ℂ (head 2) mid :=
  ⟨head_analytic 1 (by norm_num [mid]) (by norm_num [mid]),
   head_analytic 2 (by norm_num [mid]) (by norm_num [mid])⟩

/-- The signed currents of the two actual completed heads cannot both vanish
on the dividing line at height 4. The completion and its derivative are shared. -/
theorem completed_heads_separate : 0 < current (head 1) mid ∨ current (head 2) mid < 0 := by
  have hA : current (head 1) mid = current completionFactor mid / 4 := by
    rw [head_one_eq,product_current hL.1.differentiableAt (differentiableAt_const (c := (1/2:ℂ)))]
    norm_num [current,routeCurrent]
    ring
  have hB := product_current hL.1.differentiableAt (raw_derivative 3 mid).differentiableAt
  rw [← head_two_eq] at hB
  by_cases h : 0 < current (head 1) mid
  · exact Or.inl h
  · right
    have hDL : current completionFactor mid ≤ 0 := by rw [hA] at h; linarith
    rw [hB]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _) hDL)
      (mul_neg_of_pos_of_neg (normSq_pos.mpr hL.2) (raw_current_negative 3 (by norm_num) mid rfl))

/-- At s = 1/2 + 4i, the true tail and its two mixed products exactly cancel a
nonzero head imbalance in the full Riemann ξ function. -/
theorem full_contribution_cancels_nonzero_head :
    ∃ N : ℕ, (N = 1 ∨ N = 2) ∧ current (head N) mid ≠ 0 ∧
      current (retainedTail N) mid + mixed N mid = -current (head N) mid := by
  obtain h | h := completed_heads_separate
  · exact ⟨1,Or.inl rfl,h.ne',by linarith [full_current_at_every_depth 1 (s := mid) (by norm_num [mid]) (by norm_num [mid]),total_mid_current]⟩
  · exact ⟨2,Or.inr rfl,h.ne,by linarith [full_current_at_every_depth 2 (s := mid) (by norm_num [mid]) (by norm_num [mid]),total_mid_current]⟩

private theorem near_line_negative {H : ℂ → ℂ} (hH : AnalyticAt ℂ H mid) (hn : current H mid ≠ 0) :
    ∃ a : ℚ, 0 < a ∧ a < 1 ∧ outward H (rationalPoint (a,4)) < 0 := by
  let path (x : ℝ) : ℂ := ⟨x,4⟩
  have hc : ContinuousAt (current H) mid := by
    unfold current routeCurrent
    exact (continuous_normSq.continuousAt.comp (hH.continuousAt.add hH.deriv.continuousAt)).sub
      (continuous_normSq.continuousAt.comp (hH.continuousAt.sub hH.deriv.continuousAt))
  have hp0 : Continuous (fun x : ℝ => (x,(4:ℝ))) := continuous_id.prodMk continuous_const
  have hp : Continuous path := equivRealProdCLM.symm.continuous.comp hp0
  have hcont : ContinuousAt (fun x : ℝ => current H (path x)) (1/2) :=
    hc.comp_of_eq (hp.continuousAt (x := (1/2:ℝ))) rfl
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hev := hcont.eventually (eventually_lt_nhds hneg)
    obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn (lt_min (by norm_num : (1/2:ℝ)<1) (lt_add_of_pos_right _ hδ))
    have har : (a:ℝ) < 1 := lt_of_lt_of_le hb (min_le_left _ _)
    have hn' : dist (a:ℝ) (1/2) < δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ha)]; linarith [lt_of_lt_of_le hb (min_le_right _ _)]
    refine ⟨a,by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1/2) ha),by exact_mod_cast har,?_⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) (Hδ hn')
  · have hev := hcont.eventually (eventually_gt_nhds hpos)
    obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn (max_lt (by norm_num : (0:ℝ)<1/2) (sub_lt_self _ hδ))
    have har : 0 < (a:ℝ) := lt_of_le_of_lt (le_max_left _ _) ha
    have hn' : dist (a:ℝ) (1/2) < δ := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hb)]; linarith [lt_of_le_of_lt (le_max_right _ _) ha]
    refine ⟨a,by exact_mod_cast har,by exact_mod_cast (lt_trans hb (by norm_num : (1/2:ℝ)<1)),?_⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hb) (Hδ hn')

/-- At a rational abscissa in the strip a true completed head of depth 1 or 2
has negative globally oriented current. This is a statement about finite heads. -/
theorem finite_heads_do_not_all_point_outward :
    ∃ (N : ℕ) (a : ℚ), (N = 1 ∨ N = 2) ∧ 0 < a ∧ a < 1 ∧ outward (head N) (rationalPoint (a,4)) < 0 := by
  obtain h | h := completed_heads_separate
  · obtain ⟨a,ha,hb,hc⟩ := near_line_negative analytic_heads.1 h.ne'
    exact ⟨1,a,Or.inl rfl,ha,hb,hc⟩
  · obtain ⟨a,ha,hb,hc⟩ := near_line_negative analytic_heads.2 h.ne
    exact ⟨2,a,Or.inr rfl,ha,hb,hc⟩

/-- The same rational witness expressed in the oriented difference of the two normalized shares. -/
theorem finite_head_negative_oriented_contrast :
    ∃ (N : ℕ) (a : ℚ), (N = 1 ∨ N = 2) ∧ 0 < a ∧ a < 1 ∧
      Wells.ContributionOrdering.orientedContrast (head N) (rationalPoint (a,4)) < 0 := by
  obtain ⟨N,a,hn,ha,hb,hc⟩ := finite_heads_do_not_all_point_outward
  exact ⟨N,a,hn,ha,hb,Wells.ContributionOrdering.negative_current_gives_negative_oriented_contrast hc⟩

/-- Earlier declaration name for the oriented difference at the finite-head witness. -/
alias finite_head_inward_contribution := finite_head_negative_oriented_contrast

end Wells.PascalHeadContributions
end

#print axioms Wells.PascalHeadContributions.head_tail_interference
#print axioms Wells.PascalHeadContributions.head_and_true_tail
#print axioms Wells.PascalHeadContributions.full_balance_at_height_four
#print axioms Wells.PascalHeadContributions.full_current_at_every_depth
#print axioms Wells.PascalHeadContributions.outward_iff_tail_and_mixed
#print axioms Wells.PascalHeadContributions.completed_heads_separate
#print axioms Wells.PascalHeadContributions.full_contribution_cancels_nonzero_head
#print axioms Wells.PascalHeadContributions.finite_heads_do_not_all_point_outward
#print axioms Wells.PascalHeadContributions.finite_head_inward_contribution
#print axioms Wells.PascalHeadContributions.finite_head_negative_oriented_contrast
