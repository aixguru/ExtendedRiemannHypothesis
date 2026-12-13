module

public import Mathlib
public import Theorem6_InitialState
public import Theorem6_XiReflection

@[expose] public section

/-! # Equilibrium of the two phase shares and their change at a zero
We use the manuscript's actual energies |F+F′|² and |F−F′|². A common
factor is removed at a multiple zero before evaluating the two shares.
-/
open Complex Filter Set
open scoped Topology ComplexConjugate
open Wells.Current Wells.InitialState Wells.XiHadamard

noncomputable section
namespace Wells.PhaseHalfTurn

def phaseSix (a b : ℂ) : ℝ :=
  normSq (a-b) / (normSq (a+b) + normSq (a-b))

/-- Rotation of the centered input exchanges the two completed route amplitudes. -/
theorem half_turn_swaps_routes (q : ℂ) :
    (centeredXi (-q) + deriv centeredXi (-q), centeredXi (-q) - deriv centeredXi (-q)) =
      (centeredXi q - deriv centeredXi q, centeredXi q + deriv centeredXi q) := by
  have hf : (fun z => centeredXi (-z)) = centeredXi := funext xi_even
  have hd := deriv_comp_neg centeredXi q
  rw [hf] at hd
  have hd' : deriv centeredXi (-q) = -deriv centeredXi q := by rw [hd, neg_neg]
  rw [xi_even, hd']
  simp [sub_eq_add_neg]

/-- Rotation and conjugation reach the same centered input precisely on the line. -/
theorem half_turn_eq_conjugate_iff (q : ℂ) : -q = conj q ↔ q.re = 0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp only [neg_re, conj_re] at hr
    linarith
  · intro h
    exact Complex.ext (by simp [h]) (by simp)

/-- Exact opposition at a single input detects that the completed value is zero. -/
theorem opposite_iff_zero (a b : ℂ) : a-b = -(a+b) ↔ a = 0 := by
  constructor
  · intro h
    have he : 2*a = 0 := by linear_combination h
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  · rintro rfl
    simp

theorem both_halves (b : ℂ) (hb : b ≠ 0) :
    phaseTwo 0 b = 1/2 ∧ phaseSix 0 b = 1/2 := by
  have hp := normSq_pos.mpr hb
  simp only [phaseTwo, phaseSix, zero_add, zero_sub, normSq_neg]
  constructor <;> field_simp <;> linarith

/-- Any reassignment of a row and its derivative between the head and full tail
preserves both contributions separately. -/
theorem transfer_halves (a b da db u du : ℂ) :
    let f := (a+u)+(b-u)
    let d := (da+du)+(db-du)
    (phaseTwo f d, phaseSix f d) = (phaseTwo (a+b) (da+db), phaseSix (a+b) (da+db)) := by
  dsimp only
  rw [show (a+u)+(b-u) = a+b by ring, show (da+du)+(db-du) = da+db by ring]

/-- The normalized difference is defined by the actual squared route amplitudes. -/
def imbalance (a b : ℂ) : ℝ := (phaseTwo a b - phaseSix a b)/2

private theorem imbalance_formula (a b : ℂ) :
    imbalance a b = (a*conj b).re / (normSq a + normSq b) := by
  have hdiff := equation_12 a b
  change normSq (a+b) - normSq (a-b) = _ at hdiff
  have hreal : (b*conj a).re = (a*conj b).re := by simp only [mul_re, conj_re, conj_im]; ring
  have hsum : normSq (a+b) + normSq (a-b) = 2*(normSq a + normSq b) := by
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im]; ring
  rw [imbalance, phaseTwo, phaseSix, ← sub_div, hdiff, hreal, hsum]
  by_cases hz : normSq a + normSq b = 0
  · simp [hz]
  · field_simp [hz]
    ring

private theorem imbalance_scale (k a b : ℂ) (hk : k ≠ 0) :
    imbalance (k*a) (k*b) = imbalance a b := by
  have hs : (k*a)*conj (k*b) = (normSq k : ℂ)*(a*conj b) := by
    rw [map_mul, ← mul_conj]; ring
  rw [imbalance_formula, imbalance_formula, hs, re_ofReal_mul, normSq_mul, normSq_mul, ← mul_add]
  exact mul_div_mul_left _ _ (normSq_pos.mpr hk).ne'

theorem factored_values {F B : ℂ → ℂ} {p : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B p)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^(n+1)*B z) :
    ∀ᶠ z in 𝓝 p, F z = (z-p)^n*((z-p)*B z) ∧
      deriv F z = (z-p)^n*((n+1 : ℂ)*B z + (z-p)*deriv B z) := by
  filter_upwards [hf, hf.deriv, hB.eventually_analyticAt] with z hz hd ha
  constructor
  · rw [hz, pow_succ, mul_assoc]
  · rw [hd]
    have hsub : HasDerivAt (fun w : ℂ => w-p) 1 z := (hasDerivAt_id z).sub_const p
    have hder := (hsub.pow (n+1)).mul ha.differentiableAt.hasDerivAt
    change HasDerivAt (fun w : ℂ => (w-p)^(n+1) * B w) _ z at hder
    rw [hder.deriv]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one,
      Pi.pow_apply, Pi.mul_apply, pow_succ]
    ring

private theorem shares_scale (k a b : ℂ) (hk : k ≠ 0) :
    (phaseTwo (k*a) (k*b), phaseSix (k*a) (k*b)) = (phaseTwo a b, phaseSix a b) := by
  simp only [phaseTwo, phaseSix, ← mul_add, ← mul_sub, normSq_mul,
    mul_div_mul_left _ _ (normSq_pos.mpr hk).ne']

/-- The individual shares extend continuously to a half each across a zero,
using its local analytic factor. The limit is over the entire punctured plane
near the zero, allowing arbitrary directions and curved approaches. -/
theorem shares_limit_at_zero {F B : ℂ → ℂ} {p : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^(n+1)*B z) :
    Tendsto (fun z => (phaseTwo (F z) (deriv F z), phaseSix (F z) (deriv F z)))
      (𝓝[≠] p) (𝓝 (1/2,1/2)) := by
  let a := fun z : ℂ => (z-p)*B z
  let b := fun z : ℂ => (n+1 : ℂ)*B z + (z-p)*deriv B z
  let d := (n+1 : ℂ)*B p
  have hu : Tendsto (fun z : ℂ => z-p) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p)).sub_const p
  have ha : Tendsto a (𝓝 p) (𝓝 0) := by simpa [a] using hu.mul hB.continuousAt.tendsto
  have hd : Tendsto b (𝓝 p) (𝓝 d) := by
    simpa [b,d] using (hB.continuousAt.tendsto.const_mul (n+1 : ℂ)).add
      (hu.mul hB.deriv.continuousAt.tendsto)
  have hne : d ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hb
  have hsum : normSq (0+d) + normSq (0-d) ≠ 0 := by
    simp only [zero_add, zero_sub, normSq_neg]
    exact (add_pos (normSq_pos.mpr hne) (normSq_pos.mpr hne)).ne'
  have hplus := (continuous_normSq.tendsto _).comp (ha.add hd)
  have hminus := (continuous_normSq.tendsto _).comp (ha.sub hd)
  have hboth : Tendsto (fun z => (phaseTwo (a z) (b z), phaseSix (a z) (b z)))
      (𝓝 p) (𝓝 (phaseTwo 0 d,phaseSix 0 d)) :=
    (hplus.div (hplus.add hminus) hsum).prodMk_nhds (hminus.div (hplus.add hminus) hsum)
  rw [(both_halves d hne).1, (both_halves d hne).2] at hboth
  apply (hboth.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(factored_values hB hf).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := p) (s := {p}ᶜ)] with z hz hzp
  rw [hz.1, hz.2]
  exact (shares_scale _ _ _ (pow_ne_zero n (sub_ne_zero.mpr hzp))).symm

theorem xi_both_shares_tend_to_half (p : Zero) :
    Tendsto (fun z => (phaseTwo (centeredXi z) (deriv centeredXi z),
      phaseSix (centeredXi z) (deriv centeredXi z))) (𝓝[≠] p.1) (𝓝 (1/2,1/2)) := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  change centeredXi =ᶠ[𝓝 p.1] fun z => (z-p.1)^(multiplicity p)*B z at hf
  have hm := mult_pos p
  cases h : multiplicity p with
  | zero => omega
  | succ n =>
    rw [h] at hf
    exact shares_limit_at_zero hB hb hf

/-- At a zero of multiplicity n+1, twice this limit is the directional
rate of change of C₂−C₆. The parameter h is real and can have either sign. -/
theorem directional_imbalance {F B : ℂ → ℂ} {p : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^(n+1)*B z) (v : ℂ) (hv : v ≠ 0) :
    Tendsto (fun h : ℝ => imbalance (F (p+h*v)) (deriv F (p+h*v)) / h)
      (𝓝[≠] 0) (𝓝 (v.re/(n+1 : ℝ))) := by
  let z (h : ℝ) := p+(h:ℂ)*v
  let a (h : ℝ) := (z h-p)*B (z h)
  let b (h : ℝ) := (n+1 : ℂ)*B (z h) + (z h-p)*deriv B (z h)
  have hz : Tendsto z (𝓝 0) (𝓝 p) := by
    have h : Continuous z := by
      unfold z
      fun_prop
    simpa only [z, ofReal_zero, zero_mul, add_zero] using h.tendsto 0
  have hu : Tendsto (fun h => z h-p) (𝓝 0) (𝓝 0) := by simpa using hz.sub_const p
  have hval := hB.continuousAt.tendsto.comp hz
  have hder := hB.deriv.continuousAt.tendsto.comp hz
  have ha : Tendsto a (𝓝 0) (𝓝 0) := by simpa [a] using hu.mul hval
  have hd : Tendsto b (𝓝 0) (𝓝 ((n+1 : ℂ)*B p)) := by
    simpa [b] using (hval.const_mul (n+1 : ℂ)).add (hu.mul hder)
  have hm : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hmR : (n+1 : ℝ) ≠ 0 := by positivity
  have hden := (normSq_pos.mpr (mul_ne_zero hm hb)).ne'
  have limit := (continuous_re.tendsto _).comp
    ((hval.const_mul v).mul ((continuous_conj.tendsto _).comp hd))
  have hnorm := ((continuous_normSq.tendsto _).comp ha).add
    ((continuous_normSq.tendsto _).comp hd)
  have hquot := limit.div hnorm (by simpa using hden)
  have evaluation : (v*B p*conj ((n+1 : ℂ)*B p)).re /
      (normSq (0:ℂ) + normSq ((n+1 : ℂ)*B p)) = v.re/(n+1 : ℝ) := by
    have hc : (n+1 : ℂ) = ((n+1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, map_mul, conj_ofReal]
    rw [show v*B p*((↑(n+1 : ℝ) : ℂ)*conj (B p)) =
      ((↑(n+1 : ℝ) : ℂ) * (normSq (B p) : ℂ))*v by rw [← mul_conj]; ring]
    rw [mul_assoc, re_ofReal_mul, re_ofReal_mul, normSq_mul, normSq_ofReal, map_zero, zero_add]
    field_simp [hmR, (normSq_pos.mpr hb).ne'] <;> ring
  rw [evaluation] at hquot
  apply (hquot.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(hz.eventually (factored_values hB hf)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ)] with h hfac hnot
  have hne : h ≠ 0 := hnot
  have hsub : z h-p = (h:ℂ)*v := by simp [z]
  have hk : (z h-p)^n ≠ 0 := pow_ne_zero _ (hsub ▸ mul_ne_zero (ofReal_ne_zero.mpr hne) hv)
  change _ = imbalance (F (z h)) (deriv F (z h)) / h
  rw [hfac.1, hfac.2, imbalance_scale _ _ _ hk]
  change _ = imbalance (a h) (b h) / h
  rw [imbalance_formula]
  change (v*B (z h)*conj (b h)).re / (normSq (a h) + normSq (b h)) = _
  have han : a h*conj (b h) = (h:ℂ)*(v*B (z h)*conj (b h)) := by
    dsimp [a]; rw [hsub]; ring
  rw [han, re_ofReal_mul, mul_div_assoc, mul_div_cancel_left₀ _ hne]

/-- Both normalized shares at each actual xi zero and its exact radial reading. -/
theorem xi_halves_and_radial_limit (p : Zero) :
    (∃ B : ℂ → ℂ, AnalyticAt ℂ B p.1 ∧ B p.1 ≠ 0 ∧
      (centeredXi =ᶠ[𝓝 p.1] fun z => (z-p.1)^(multiplicity p)*B z) ∧
      phaseTwo 0 ((multiplicity p : ℂ)*B p.1) = 1/2 ∧
      phaseSix 0 ((multiplicity p : ℂ)*B p.1) = 1/2) ∧
    Tendsto (fun h : ℝ => imbalance (centeredXi (p.1+h*p.1)) (deriv centeredXi (p.1+h*p.1)) / h)
      (𝓝[≠] 0) (𝓝 (p.1.re / (multiplicity p : ℝ))) := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  change centeredXi =ᶠ[𝓝 p.1] fun z => (z-p.1)^(multiplicity p)*B z at hf
  have hm := mult_pos p
  have hp : p.1 ≠ 0 := by
    intro h
    exact Wells.XiReflection.centeredXi_real_ne_zero 0 (by simpa [h] using p.2)
  constructor
  · exact ⟨B,hB,hb,hf,both_halves _ (mul_ne_zero (by exact_mod_cast hm.ne') hb)⟩
  · cases hj : multiplicity p with
    | zero => omega
    | succ n =>
      rw [hj] at hf
      simpa only [Nat.cast_succ] using directional_imbalance hB hb hf p.1 hp

theorem radial_stationarity_iff_RH :
    (∀ p : Zero, Tendsto (fun h : ℝ =>
      imbalance (centeredXi (p.1+h*p.1)) (deriv centeredXi (p.1+h*p.1)) / h)
      (𝓝[≠] 0) (𝓝 0)) ↔ RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  constructor
  · intro h q hq
    let p : Zero := ⟨q,hq⟩
    have he := tendsto_nhds_unique (xi_halves_and_radial_limit p).2 (h p)
    exact (div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast (mult_pos p).ne')
  · intro h p
    simpa [h p.1 p.2] using (xi_halves_and_radial_limit p).2

end Wells.PhaseHalfTurn
end

#print axioms Wells.PhaseHalfTurn.half_turn_swaps_routes
#print axioms Wells.PhaseHalfTurn.half_turn_eq_conjugate_iff
#print axioms Wells.PhaseHalfTurn.opposite_iff_zero
#print axioms Wells.PhaseHalfTurn.both_halves
#print axioms Wells.PhaseHalfTurn.transfer_halves
#print axioms Wells.PhaseHalfTurn.xi_both_shares_tend_to_half
#print axioms Wells.PhaseHalfTurn.directional_imbalance
#print axioms Wells.PhaseHalfTurn.xi_halves_and_radial_limit
#print axioms Wells.PhaseHalfTurn.radial_stationarity_iff_RH
