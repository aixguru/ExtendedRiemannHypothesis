module

public import Mathlib
public import Theorem6_PascalHeadContributions
public import Theorem6_FixedCompletion

@[expose] public section

/-! # Signed current with the exact Pascal–Hasse remainder

The Cauchy estimate controls the derivative of the actual analytic tail. Both
mixed products are included in the signed-current bound. The input may be at
any height in the open strip.
-/

open Complex Filter Set Metric
open scoped Topology ComplexConjugate
open Wells.Current Wells.ForwardRateCheck Wells.PascalHeadContributions Wells.D4ActualZeta

noncomputable section
namespace Wells.CurrentCertificate

/-- The explicit factor in the modulus bound for the completed tail. -/
def tailPrefactor (s : ℂ) : ℝ := ‖completionFactor s‖ * Real.Gamma s.re / ‖Gamma s‖

private theorem continuous_tailPrefactor {s : ℂ} (hs : s ∈ strip) : ContinuousAt tailPrefactor s := by
  have hreal : ContinuousAt Real.Gamma s.re :=
    (Real.differentiableAt_Gamma (fun n h => by linarith [hs.1,Nat.cast_nonneg (α := ℝ) n])).continuousAt
  have hg : ContinuousAt Gamma s := (Complex.differentiableAt_Gamma s (fun n h => by
    have he := congrArg re h
    simp only [neg_re,natCast_re] at he
    linarith [hs.1,Nat.cast_nonneg (α := ℝ) n])).continuousAt
  have hc := (completion_on_strip hs.1 hs.2).1.continuousAt.norm
  exact (hc.mul (hreal.comp continuous_re.continuousAt)).div hg.norm (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hs.1))

theorem compact_tail_majorant {s : ℂ} {r : ℝ} (hdisc : closedBall s r ⊆ strip) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ closedBall s r, tailPrefactor u ≤ M := by
  have hcont : ContinuousOn tailPrefactor (closedBall s r) := fun u hu =>
    (continuous_tailPrefactor (hdisc hu)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall s r).bddAbove_image hcont
  exact ⟨max 1 B,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun u hu =>
    (hB ⟨u,hu,rfl⟩).trans (le_max_right _ _)⟩

theorem strip_contains_disc {s : ℂ} (hs : s ∈ strip) :
    ∃ r : ℝ, 0 < r ∧ closedBall s r ⊆ strip := by
  have hopen : IsOpen strip := continuous_re.isOpen_preimage _ isOpen_Ioo
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen s hs
  have hhalf : r/2 < r := by linarith
  exact ⟨r/2,by positivity,fun _ hu => hball (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt hhalf))⟩

private theorem tail_germ (N : ℕ) {s : ℂ} (hs : s ∈ strip) :
    retainedTail N =ᶠ[𝓝 s] fun u => total u - head N u := by
  have ho : IsOpen strip := continuous_re.isOpen_preimage _ isOpen_Ioo
  filter_upwards [ho.mem_nhds hs] with u hu
  rw [← head_and_true_tail N hu.1 hu.2]
  ring

private theorem tail_deriv_eq (N : ℕ) {s : ℂ} (hs : s ∈ strip) :
    deriv (retainedTail N) s = deriv total s - deriv (head N) s :=
  (tail_germ N hs).deriv.self_of_nhds.trans
    (((total_analytic s).differentiableAt.hasDerivAt.sub (head_analytic N hs.1 hs.2).differentiableAt.hasDerivAt).deriv)

theorem retainedTail_bound (N : ℕ) {s : ℂ} (hs : s ∈ strip) :
    ‖retainedTail N s‖ ≤ (1/2:ℝ)^N * tailPrefactor s := by
  rw [retainedTail,norm_mul,tailPrefactor]
  calc
    _ ≤ ‖completionFactor s‖ * ((1/2:ℝ)^N * Real.Gamma s.re / ‖Gamma s‖) :=
      mul_le_mul_of_nonneg_left (Wells.HasseTail.tail_bound N hs.1) (norm_nonneg _)
    _ = _ := by ring

/-- Cauchy bounds the derivative from the same exact tail on the disk boundary. -/
theorem value_and_derivative_tail_bound (N : ℕ) {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hdisc : closedBall s r ⊆ strip) (hM : ∀ u ∈ closedBall s r, tailPrefactor u ≤ M) :
    ‖retainedTail N s‖ ≤ (1/2:ℝ)^N * M ∧
    ‖deriv (retainedTail N) s‖ ≤ ((1/2:ℝ)^N * M) / r := by
  have hbound (u : ℂ) (hu : u ∈ closedBall s r) : ‖retainedTail N u‖ ≤ (1/2:ℝ)^N * M :=
    (retainedTail_bound N (hdisc hu)).trans (mul_le_mul_of_nonneg_left (hM u hu) (by positivity))
  have hdiff : DifferentiableOn ℂ (retainedTail N) strip := by
    intro u hu
    exact (((total_analytic u).sub (head_analytic N hu.1 hu.2)).congr (tail_germ N hu).symm).differentiableAt.differentiableWithinAt
  exact ⟨hbound s (mem_closedBall_self hr.le),
    norm_deriv_le_of_forall_mem_sphere_norm_le hr (hdiff.diffContOnCl_ball hdisc)
      (fun u hu => hbound u (sphere_subset_closedBall hu))⟩

private theorem abs_real_product_le (v w : ℂ) : |(v * conj w).re| ≤ ‖v‖ * ‖w‖ := by
  simpa only [norm_mul,norm_conj] using abs_re_le_norm (v * conj w)

/-- One bound includes the tail current and both mixed products. -/
theorem signed_current_error (N : ℕ) {s : ℂ} (hs : s ∈ strip) {A B : ℝ}
    (hA : ‖retainedTail N s‖ ≤ A) (hB : ‖deriv (retainedTail N) s‖ ≤ B) :
    |current total s - current (head N) s| ≤
      4 * (‖deriv (head N) s‖ * A + ‖head N s‖ * B + A * B) := by
  let H := head N s
  let Hd := deriv (head N) s
  let T := retainedTail N s
  let Td := deriv (retainedTail N) s
  have h : current total s - current (head N) s =
      4 * ((Hd*conj T).re + (Td*conj H).re + (Td*conj T).re) := by
    rw [full_current_at_every_depth N hs.1 hs.2]
    have htail : current (retainedTail N) s = 4*(Td*conj T).re := equation_12 _ _
    rw [htail,mixed,add_re]
    change _ + 4 * (Td * conj T).re + 4 * ((Hd * conj T).re + (Td * conj H).re) - _ = _
    ring
  rw [h,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ |(Hd*conj T).re| + |(Td*conj H).re| + |(Td*conj T).re| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖Hd‖ * A + ‖H‖ * B + A * B := by
      have h₁ := (abs_real_product_le Hd T).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg Hd))
      have h₂ := (abs_real_product_le Td H).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg H))
      have h₃ := (abs_real_product_le Td T).trans (mul_le_mul hB hA (norm_nonneg T) ((norm_nonneg Td).trans hB))
      rw [mul_comm B ‖H‖] at h₂
      rw [mul_comm B A] at h₃
      exact add_le_add (add_le_add h₁ h₂) h₃

def orientedError (N : ℕ) (s : ℂ) (r M : ℝ) : ℝ :=
  let A := (1/2:ℝ)^N * M
  let B := A/r
  |s.re-1/2| * (4 * (‖deriv (head N) s‖ * A + ‖head N s‖ * B + A * B))

/-- A single verified enclosure for (33e), of either sign. -/
theorem outward_enclosure (N : ℕ) {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hdisc : closedBall s r ⊆ strip) (hM : ∀ u ∈ closedBall s r, tailPrefactor u ≤ M) :
    |outward total s - outward (head N) s| ≤ orientedError N s r M := by
  have hs := hdisc (mem_closedBall_self hr.le)
  obtain ⟨hA,hB⟩ := value_and_derivative_tail_bound N hr hdisc hM
  rw [outward,outward,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (signed_current_error N hs hA hB) (abs_nonneg _)

theorem decisive_outward_sign (N : ℕ) {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hdisc : closedBall s r ⊆ strip) (hM : ∀ u ∈ closedBall s r, tailPrefactor u ≤ M) :
    (orientedError N s r M < outward (head N) s → 0 < outward total s) ∧
    (outward (head N) s < -orientedError N s r M → outward total s < 0) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (outward_enclosure N hr hdisc hM)
  constructor <;> intro h <;> linarith

/-- At any fixed input with strict current, the certified interval eventually
has that same strict sign. The depth is quantified independently at each input. -/
theorem eventual_sign_certificate {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hdisc : closedBall s r ⊆ strip) (hM : ∀ u ∈ closedBall s r, tailPrefactor u ≤ M) :
    (0 < outward total s → ∀ᶠ N in (atTop : Filter ℕ), orientedError N s r M < outward (head N) s) ∧
    (outward total s < 0 → ∀ᶠ N in (atTop : Filter ℕ), outward (head N) s < -orientedError N s r M) := by
  have hs := hdisc (mem_closedBall_self hr.le)
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have ha : Tendsto (fun N : ℕ => (1/2:ℝ)^N * M) atTop (𝓝 0) := by simpa using hh.mul_const M
  have hb : Tendsto (fun N : ℕ => ((1/2:ℝ)^N * M)/r) atTop (𝓝 0) := by simpa using ha.div_const r
  have ht : Tendsto (fun N : ℕ => retainedTail N s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => (value_and_derivative_tail_bound N hr hdisc hM).1) ha
  have htd : Tendsto (fun N : ℕ => deriv (retainedTail N) s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => (value_and_derivative_tail_bound N hr hdisc hM).2) hb
  have hhead : Tendsto (fun N : ℕ => head N s) atTop (𝓝 (total s)) := by
    have ho (N : ℕ) : total s - retainedTail N s = head N s := by rw [← head_and_true_tail N hs.1 hs.2]; ring
    simpa only [sub_zero,ho] using (tendsto_const_nhds (x := total s)).sub ht
  have hder : Tendsto (fun N : ℕ => deriv (head N) s) atTop (𝓝 (deriv total s)) := by
    have ho (N : ℕ) : deriv total s - deriv (retainedTail N) s = deriv (head N) s := by rw [tail_deriv_eq N hs]; ring
    simpa only [sub_zero,ho] using (tendsto_const_nhds (x := deriv total s)).sub htd
  have herror : Tendsto (fun N : ℕ => orientedError N s r M) atTop (𝓝 0) := by
    have ht₂ := (((hder.norm.mul ha).add (hhead.norm.mul hb)).add (ha.mul hb)).const_mul (4:ℝ)
    simpa [orientedError] using ht₂.const_mul |s.re-1/2|
  have hcur : Tendsto (fun N : ℕ => outward (head N) s) atTop (𝓝 (outward total s)) := by
    simpa only [outward,current,routeCurrent,Function.comp_apply] using
      ((continuous_normSq.continuousAt.tendsto.comp (hhead.add hder)).sub
        (continuous_normSq.continuousAt.tendsto.comp (hhead.sub hder))).const_mul (s.re-1/2)
  constructor
  · intro hp
    have hlim : Tendsto (fun N : ℕ => outward (head N) s - orientedError N s r M) atTop
        (𝓝 (outward total s)) := by simpa only [sub_zero] using hcur.sub herror
    exact (hlim.eventually (eventually_gt_nhds hp)).mono (fun _ h => sub_pos.mp h)
  · intro hn
    have hlim : Tendsto (fun N : ℕ => outward (head N) s + orientedError N s r M) atTop
        (𝓝 (outward total s)) := by simpa only [add_zero] using hcur.add herror
    exact (hlim.eventually (eventually_lt_nhds hn)).mono (fun _ h => by linarith)

private theorem rational_sign_current_agrees {s : ℂ} (hs : s ∈ strip) :
    outward total s = outward (Wells.FixedCompletion.completed ℚ riemannZeta) s := by
  have hopen : IsOpen strip := continuous_re.isOpen_preimage _ isOpen_Ioo
  have he : total =ᶠ[𝓝 s] Wells.FixedCompletion.completed ℚ riemannZeta := by
    filter_upwards [hopen.mem_nhds hs] with u hu
    rw [Wells.FixedCompletion.rational_completion_eq_xi hu]
    unfold total centeredXi
    rw [show (1/2:ℂ)+(u-1/2)=u by ring]
  simp only [outward,current,he.self_of_nhds,he.deriv.self_of_nhds]

/-- Exclusion of strictly negative Pascal certificates at every positive rational
test point suffices. The same finite test eventually detects any strict violation
of the full current inequality at an individual test point. -/
theorem no_negative_certificate_implies_RH
    (hcert : ∀ a b : ℚ, 0 < a → a < 1 → 0 < b →
      ∀ r M : ℝ, 0 < r → closedBall (rationalPoint (a,b)) r ⊆ strip →
      (∀ u ∈ closedBall (rationalPoint (a,b)) r, tailPrefactor u ≤ M) →
      ∀ N : ℕ, -orientedError N (rationalPoint (a,b)) r M ≤ outward (head N) (rationalPoint (a,b))) :
    RiemannHypothesis := by
  have hZ := Wells.FixedCompletion.riemann_zeta_is_rational_continuation
  have hsign : ∀ a b : ℚ, 0 < a → a < 1 → 0 < b →
      0 ≤ outward (Wells.FixedCompletion.completed ℚ riemannZeta) (rationalPoint (a,b)) := by
    intro a b ha hb hy
    let s := rationalPoint (a,b)
    have hs : s ∈ strip := by
      change 0 < (a:ℝ) ∧ (a:ℝ) < 1
      exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
    change 0 ≤ outward (Wells.FixedCompletion.completed ℚ riemannZeta) s
    rw [← rational_sign_current_agrees hs]
    by_contra! hn
    obtain ⟨r,hr,hdisc⟩ := strip_contains_disc hs
    obtain ⟨M,_,hM⟩ := compact_tail_majorant hdisc
    obtain ⟨N,hN⟩ := ((eventual_sign_certificate hr hdisc hM).2 hn).exists
    exact (not_le_of_gt hN) (hcert a b ha hb hy r M hr hdisc hM N)
  have hrate := Wells.FixedCompletion.fixed_completion_rational_sign_implies_rates ℚ hZ hsign
  apply xi_confinement_iff_RH.mp
  intro q hz
  let s := (1/2:ℂ)+q
  have h₁ := xi_right_bound q hz
  have h₂ := xi_right_bound (-q) ((xi_even q).trans hz)
  have hs : s ∈ strip := by
    change 0 < s.re ∧ s.re < 1
    simp only [s,add_re,div_ofNat_re,one_re,neg_re] at *
    constructor <;> linarith
  have hz' : riemannZeta s = 0 := by
    apply (Wells.FixedCompletion.fixed_completion_same_zeros ℚ hs).mp
    rw [Wells.FixedCompletion.rational_completion_eq_xi hs]
    exact hz
  have hl := (Wells.FiveD4NumberFields.rate_criterion_iff ℚ hZ).mp hrate s ⟨hs.1,hs.2,hz'⟩
  simp only [s,add_re,div_ofNat_re,one_re] at hl
  linarith

end Wells.CurrentCertificate
end

#print axioms Wells.CurrentCertificate.compact_tail_majorant
#print axioms Wells.CurrentCertificate.strip_contains_disc
#print axioms Wells.CurrentCertificate.value_and_derivative_tail_bound
#print axioms Wells.CurrentCertificate.signed_current_error
#print axioms Wells.CurrentCertificate.outward_enclosure
#print axioms Wells.CurrentCertificate.decisive_outward_sign
#print axioms Wells.CurrentCertificate.eventual_sign_certificate
#print axioms Wells.CurrentCertificate.no_negative_certificate_implies_RH
