module

public import Mathlib
public import Theorem6_Current

@[expose] public section

/-! # Initial state, exact row transfer, and the local phase-2 share
Theorems for the head and the complete analytic tail in equations (21)–(24)
of Royce Nathan Wells's Essential manuscript. The local share calculation
below uses the actual centered xi and its finite analytic multiplicities.
-/

open Complex Filter Set
open scoped Topology BigOperators ComplexConjugate
open Wells.Current

noncomputable section
namespace Wells.InitialState

/-- Equation (21), applied to any pointwise convergent sequence of rows. -/
theorem head_add_tail {row : ℕ → ℂ} (h : Summable row) (L : ℂ) (N : ℕ) :
    L * (∑ n ∈ Finset.range N, row n) + L * (∑' n, row (n + N)) = L * ∑' n, row n := by
  rw [← mul_add, h.sum_add_tsum_nat_add]

/-- The empty head leaves the entire row sum in the tail. -/
theorem initial_tail (row : ℕ → ℂ) (L : ℂ) :
    (L * (∑ n ∈ Finset.range 0, row n), L * (∑' n, row (n + 0))) =
      (0, L * ∑' n, row n) := by simp

/-- Current at a split of the completed amplitude into its head and tail. -/
def splitCurrent (H T : ℂ → ℂ) (q : ℂ) :=
  routeCurrent (H q + T q) (deriv H q + deriv T q)

/-- When H+T agrees locally with F as in (22), the completed current at the split
is exactly the current of F. Differentiation uses only local holomorphy. -/
theorem completed_split {H T F : ℂ → ℂ} {q : ℂ}
    (hH : DifferentiableAt ℂ H q) (hT : DifferentiableAt ℂ T q)
    (hs : (fun z => H z + T z) =ᶠ[𝓝 q] F) : splitCurrent H T q = current F q := by
  have hd := ((hH.hasDerivAt.add hT.hasDerivAt).congr_of_eventuallyEq hs.symm).deriv
  rw [splitCurrent, current, hs.eq_of_nhds, hd]

theorem zero_row (q : ℂ) : splitCurrent (fun _ => 0) centeredXi q = current centeredXi q := by
  simp [splitCurrent, current]

/-- At any row, moving the same value and derivative from tail to head
preserves the full current. -/
theorem transfer_preserves_current (a b da db inc dinc : ℂ) :
    routeCurrent ((a+inc)+(b-inc)) ((da+dinc)+(db-dinc)) = routeCurrent (a+b) (da+db) := by
  congr 1 <;> ring

/-- All cross terms in the head–tail split. -/
theorem split_current_expansion (a b da db : ℂ) :
    routeCurrent (a+b) (da+db) = routeCurrent a da + routeCurrent b db +
      4 * (da * conj b + db * conj a).re := by
  simp only [equation_12, map_add, mul_add, add_mul, add_re]
  ring

def phaseTwo (a b : ℂ) : ℝ := normSq (a+b) / (normSq (a+b) + normSq (a-b))

private theorem share_centered (a b : ℂ) (hb : b ≠ 0) :
    phaseTwo a b - 1/2 = (a / b).re / (1 + normSq (a / b)) := by
  let t := a / b
  have h : a = b*t := by dsimp [t]; field_simp
  have h1 : a+b = b*(t+1) := by rw [h]; ring
  have h2 : a-b = b*(t-1) := by rw [h]; ring
  have hs : 0 < 1 + normSq t := by linarith [normSq_nonneg t]
  have ht : normSq (t+1) + normSq (t-1) = 2*(1+normSq t) := by
    simp only [normSq_apply, add_re, one_re, add_im, one_im, sub_re, sub_im]; ring
  change phaseTwo a b - 1/2 = t.re / (1+normSq t)
  rw [phaseTwo, h1, h2, normSq_mul, normSq_mul, ← mul_add, ht]
  field_simp [(normSq_pos.mpr hb).ne', hs.ne']
  simp only [normSq_apply, add_re, one_re, add_im, one_im]
  ring

private theorem finite_zero_share_limit {F B : ℂ → ℂ} {p : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (heq : F =ᶠ[𝓝 p] fun z => (z-p)^(n+1) * B z) :
    Tendsto (fun h : ℝ => (phaseTwo (F (p+h)) (deriv F (p+h)) - 1/2)/h)
      (𝓝[≠] 0) (𝓝 (1/(n+1 : ℝ))) := by
  let z (h : ℝ) := p + (h : ℂ)
  have hz : Tendsto z (𝓝 0) (𝓝 p) := by
    have h : Continuous z := by
      unfold z
      fun_prop
    simpa only [ContinuousAt, z, ofReal_zero, add_zero] using h.continuousAt (x := 0)
  have hdz : ∀ᶠ w in 𝓝 p, deriv F w =
      (n+1 : ℂ)*(w-p)^n*B w + (w-p)^(n+1)*deriv B w := by
    filter_upwards [heq.deriv, hB.eventually_analyticAt] with w hw ha
    rw [hw]
    have hi : HasDerivAt (fun u : ℂ => u-p) 1 w := (hasDerivAt_id w).sub_const p
    have hd := (hi.pow (n + 1)).mul ha.differentiableAt.hasDerivAt
    change HasDerivAt (fun u : ℂ => (u-p)^(n+1) * B u) _ w at hd
    simpa [Nat.cast_add, add_comm, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
  let c (h : ℝ) := (n+1 : ℂ)*B (z h) + (h : ℂ)*deriv B (z h)
  let R (h : ℝ) := B (z h) / c h
  have hval := hB.continuousAt.tendsto.comp hz
  have hdval := hB.deriv.continuousAt.tendsto.comp hz
  have hcoe : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ))
  have hc : Tendsto c (𝓝 0) (𝓝 ((n+1 : ℂ)*B p)) := by
    simpa [c] using (hval.const_mul (n+1 : ℂ)).add (hcoe.mul hdval)
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hcp := mul_ne_zero hn hb
  have hR : Tendsto R (𝓝 0) (𝓝 (1/(n+1 : ℂ))) := by
    have hr : B p / ((n+1 : ℂ) * B p) = 1/(n+1 : ℂ) := by
      field_simp [hn, hb]
    have hd := hval.div hc hcp
    change Tendsto R (𝓝 0) (𝓝 (B p / ((n+1 : ℂ) * B p))) at hd
    rwa [hr] at hd
  have hsmall := hcoe.mul hR
  have hlim : Tendsto (fun h => (R h).re / (1 + normSq ((h : ℂ)*R h)))
      (𝓝 0) (𝓝 (1/(n+1 : ℝ))) := by
    have hss : Tendsto (fun h : ℝ => normSq ((h : ℂ)*R h)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, map_zero] using (continuous_normSq.tendsto _).comp hsmall
    have hre : ((1/(n+1 : ℂ))).re = 1/(n+1 : ℝ) := by
      have he : (↑(1/(n+1 : ℝ)) : ℂ) = 1/(n+1 : ℂ) := by push_cast; rfl
      rw [← he, ofReal_re]
    have hratio := ((continuous_re.tendsto _).comp hR).div
      (tendsto_const_nhds.add hss) (by norm_num : (1:ℝ)+0 ≠ 0)
    change Tendsto (fun h => (R h).re / (1 + normSq ((h : ℂ)*R h)))
      (𝓝 0) (𝓝 ((1/(n+1 : ℂ)).re / (1 + 0))) at hratio
    simpa only [hre, add_zero, div_one] using hratio
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(hz.eventually heq).filter_mono nhdsWithin_le_nhds,
    (hz.eventually hdz).filter_mono nhdsWithin_le_nhds,
    (hc.eventually_ne hcp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with h hF hd hcn hneq
  have hne : h ≠ 0 := hneq
  have hp : (h : ℂ)^n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr hne)
  have hs : z h - p = (h : ℂ) := by simp [z]
  have hfd : deriv F (z h) = (h : ℂ)^n*c h := by rw [hd, hs]; simp only [c, pow_succ]; ring
  have hratio : F (z h)/deriv F (z h) = (h : ℂ)*R h := by
    rw [hF, hs, hfd, pow_succ]
    dsimp only [R]
    field_simp <;> ring
  change _ = (phaseTwo (F (z h)) (deriv F (z h)) - 1/2)/h
  rw [share_centered _ _ (hfd ▸ mul_ne_zero hp hcn), hratio, re_ofReal_mul]
  rw [mul_div_assoc h, mul_div_cancel_left₀ _ hne]

/-- At any actual zero p of the centered xi, the first horizontal change of the
normalized phase-2 share is 1/m, with m the analytic multiplicity. This also
covers common zeros of the two amplitudes through their punctured limit. -/
theorem xi_share_departure {p : ℂ} (hzero : centeredXi p = 0) :
    ∃ m : ℕ, 0 < m ∧
      (∃ B : ℂ → ℂ, AnalyticAt ℂ B p ∧ B p ≠ 0 ∧
        centeredXi =ᶠ[𝓝 p] fun z => (z-p)^m * B z) ∧
      Tendsto (fun h : ℝ => (phaseTwo (centeredXi (p+h)) (deriv centeredXi (p+h)) - 1/2)/h)
        (𝓝[≠] 0) (𝓝 (1/(m : ℝ))) := by
  have hxi : Differentiable ℂ xi := by
    unfold xi
    exact ((differentiable_const (1 : ℂ)).add ((differentiable_id.mul
      (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)).div_const 2
  have hF : AnalyticOnNhd ℂ centeredXi univ := fun q _ =>
    (hxi.comp ((differentiable_const (1/2 : ℂ)).add differentiable_id)).analyticAt q
  have hnot : ¬∀ᶠ z in 𝓝 p, centeredXi z = 0 := by
    intro hz
    have h := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ p) hz (mem_univ (1/2 : ℂ))
    norm_num [centeredXi, xi] at h
  obtain ⟨m,B,hB,hne,heq⟩ := (hF p (mem_univ _)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  change centeredXi =ᶠ[𝓝 p] (fun z => (z-p)^m*B z) at heq
  cases m with
  | zero => exact (hne (by simpa [hzero] using heq.eq_of_nhds.symm)).elim
  | succ n =>
    exact ⟨n+1, Nat.succ_pos _, ⟨B,hB,hne,heq⟩, by
      simpa only [Nat.cast_add, Nat.cast_one] using finite_zero_share_limit hB hne heq⟩

/-- A nonnegative current on a dense set of samples in the open half-strip
suffices for the complete pointwise sign. -/
theorem dense_sample_test {ι : Type*} {sample : ι → ℂ} (hs : DenseRange sample) :
    (∀ i, InHalfStrip (sample i) → 0 ≤ current centeredXi (sample i)) ↔
      (∀ q, InHalfStrip q → 0 ≤ current centeredXi q) := by
  refine ⟨?_, fun h i => h _⟩
  intro h q hq
  by_contra! hbad
  have hd : Differentiable ℂ xi := by
    unfold xi
    exact ((differentiable_const (1 : ℂ)).add ((differentiable_id.mul
      (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)).div_const 2
  have hf : Differentiable ℂ centeredXi := hd.comp ((differentiable_const (1/2 : ℂ)).add differentiable_id)
  have hdcont : Continuous (deriv centeredXi) := continuous_iff_continuousAt.mpr fun q =>
    (hf.analyticAt q).deriv.continuousAt
  have hcur : Continuous (current centeredXi) := by
    unfold current routeCurrent
    exact (continuous_normSq.comp (hf.continuous.add hdcont)).sub
      (continuous_normSq.comp (hf.continuous.sub hdcont))
  have hopen : IsOpen {z : ℂ | InHalfStrip z ∧ current centeredXi z < 0} :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt hcur continuous_const)
  obtain ⟨i,hi⟩ := hs.exists_mem_open hopen ⟨q,hq,hbad⟩
  exact (not_lt_of_ge (h i hi.1)) hi.2

/-- A countable concrete instance: both displacement and height are rational. -/
theorem rational_initial_test_implies_RH
    (h : ∀ (x y : ℚ), InHalfStrip ((x : ℂ)+(y : ℂ)*I) →
      0 ≤ splitCurrent (fun _ => 0) centeredXi ((x : ℂ)+(y : ℂ)*I)) : RiemannHypothesis := by
  let f (p : ℚ × ℚ) : ℂ :=
    equivRealProdCLM.symm ((p.1 : ℝ), (p.2 : ℝ))
  have dense : DenseRange f := equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous
  apply xi_current_nonneg_implies_RH
  apply (dense_sample_test dense).mp
  intro p
  simpa [f, equivRealProdCLM_symm_apply, zero_row] using h p.1 p.2

end Wells.InitialState
end

#print axioms Wells.InitialState.head_add_tail
#print axioms Wells.InitialState.completed_split
#print axioms Wells.InitialState.zero_row
#print axioms Wells.InitialState.transfer_preserves_current
#print axioms Wells.InitialState.split_current_expansion
#print axioms Wells.InitialState.xi_share_departure

#print axioms Wells.InitialState.dense_sample_test
#print axioms Wells.InitialState.rational_initial_test_implies_RH
