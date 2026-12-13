module

public import Mathlib

@[expose] public section

/-!
# The route current in Theorem 6 of Royce Nathan Wells's Essential manuscript

The file proves statements 3 and 4 equivalent and proves that each implies
Mathlib’s RiemannHypothesis for the actual centered Riemann xi function.
The arguments use the route energies from (3) and (7), and the analytic
factorization in Lemma 5. The forward implication explicitly takes the paired
logarithmic-derivative series (33) as input. The file can be checked in a
Mathlib v4.19.0 checkout with Lean 4.19.0 using
`lake env lean -DwarningAsError=true Theorem6_Current.lean`.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate BigOperators

namespace Wells.Current
noncomputable section

/-- Difference of the phase 2 and phase 6 energies, for value a and derivative b. -/
def routeCurrent (a b : ℂ) : ℝ := normSq (a + b) - normSq (a - b)

/-- Current of a function evaluated at q. -/
def current (F : ℂ → ℂ) (q : ℂ) : ℝ := routeCurrent (F q) (deriv F q)

/-- Equation (12), in its algebraic form. -/
theorem equation_12 (a b : ℂ) : routeCurrent a b = 4 * (b * conj a).re := by
  simp only [routeCurrent, normSq_apply, add_re, add_im, sub_re, sub_im,
    mul_re, conj_re, conj_im]
  ring

/-- Nonnegativity is equivalent to the phase 2 half-share test wherever defined.
When both energies vanish the share condition is vacuous and the current is zero. -/
theorem current_nonneg_iff_share (a b : ℂ) :
    0 ≤ routeCurrent a b ↔
      (0 < normSq (a + b) + normSq (a - b) →
        1 / 2 ≤ normSq (a + b) / (normSq (a + b) + normSq (a - b))) := by
  unfold routeCurrent
  constructor
  · intro h hpos
    apply (le_div_iff₀ hpos).mpr
    linarith
  · intro h
    by_cases hpos : 0 < normSq (a + b) + normSq (a - b)
    · have := (le_div_iff₀ hpos).mp (h hpos)
      linarith
    · linarith [normSq_nonneg (a + b), normSq_nonneg (a - b)]

def InHalfStrip (q : ℂ) : Prop := 0 < q.re ∧ q.re < 1 / 2

/-- Statements 3 and 4 in the entire open right half-strip, including common zeros. -/
theorem theorem6_three_iff_four (F : ℂ → ℂ) :
    (∀ q, InHalfStrip q → 0 ≤ current F q) ↔
    (∀ q, InHalfStrip q → 0 < normSq (F q + deriv F q) + normSq (F q - deriv F q) →
      1 / 2 ≤ normSq (F q + deriv F q) /
        (normSq (F q + deriv F q) + normSq (F q - deriv F q))) :=
  ⟨fun H q hq => (current_nonneg_iff_share _ _).mp (H q hq),
   fun H q hq => (current_nonneg_iff_share _ _).mpr (H q hq)⟩

private def coeff (B : ℂ → ℂ) (q₀ : ℂ) (n : ℕ) (h : ℝ) : ℝ :=
  (n + 1 : ℝ) * normSq (B (q₀ + h)) + h * (deriv B (q₀ + h) * conj (B (q₀ + h))).re

private theorem horizontal_limit (q₀ : ℂ) :
    Tendsto (fun h : ℝ => q₀ + (h : ℂ)) (𝓝 0) (𝓝 q₀) := by
  have h : Continuous (fun h : ℝ => q₀ + (h : ℂ)) := by fun_prop
  simpa only [ContinuousAt, ofReal_zero, add_zero] using h.continuousAt (x := 0)

private theorem coeff_diff (B : ℂ → ℂ) (q₀ : ℂ) (n : ℕ) (hB : AnalyticAt ℂ B q₀) :
    DifferentiableAt ℝ (coeff B q₀ n) 0 := by
  let shift : ℝ → ℂ := fun h => q₀ + (h : ℂ)
  have harg : DifferentiableAt ℝ shift 0 :=
    (differentiableAt_const q₀).add ofRealCLM.differentiableAt
  have hval : DifferentiableAt ℝ (B ∘ shift) 0 :=
    (show DifferentiableAt ℝ B (shift 0) by
      simpa [shift] using hB.differentiableAt.restrictScalars ℝ).comp 0 harg
  have hder : DifferentiableAt ℝ (deriv B ∘ shift) 0 :=
    (show DifferentiableAt ℝ (deriv B) (shift 0) by
      simpa [shift] using hB.deriv.differentiableAt.restrictScalars ℝ).comp 0 harg
  have hr := reCLM.differentiableAt.comp 0 hval
  have hi := imCLM.differentiableAt.comp 0 hval
  have hs := (hr.mul hr).add (hi.mul hi)
  exact ((differentiableAt_const (n + 1 : ℝ)).mul hs).add
    (differentiableAt_id.mul (reCLM.differentiableAt.comp 0
      (hder.mul ((conjCLE : ℂ ≃L[ℝ] ℂ).differentiableAt.comp 0 hval))))

private theorem current_factor {F B : ℂ → ℂ} {q₀ : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B q₀)
    (hfac : F =ᶠ[𝓝 q₀] fun z => (z - q₀) ^ (n + 1) * B z) :
    ∀ᶠ h : ℝ in 𝓝 0, current F (q₀ + h) = 4 * h ^ (2 * n + 1) * coeff B q₀ n h := by
  have H : ∀ᶠ z in 𝓝 q₀, deriv F z =
      (n + 1 : ℂ) * (z - q₀) ^ n * B z + (z - q₀) ^ (n + 1) * deriv B z := by
    filter_upwards [hfac.deriv, hB.eventually_analyticAt] with z hz ha
    rw [hz]
    have hsub : HasDerivAt (fun x : ℂ => x - q₀) 1 z := (hasDerivAt_id z).sub_const q₀
    have hd := (hsub.pow (n + 1)).mul ha.differentiableAt.hasDerivAt
    change HasDerivAt (fun x : ℂ => (x - q₀) ^ (n + 1) * B x) _ z at hd
    simpa [Nat.cast_add, add_comm, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
  filter_upwards [(horizontal_limit q₀).eventually hfac, (horizontal_limit q₀).eventually H]
    with h hf hd
  rw [current, equation_12, hf, hd]
  simp only [add_sub_cancel_left, map_mul, map_pow, conj_ofReal]
  let a := B (q₀ + (h : ℂ))
  let b := deriv B (q₀ + (h : ℂ))
  have hz : (((n + 1 : ℂ) * (h : ℂ)^n * a + (h : ℂ)^(n+1) * b) *
      ((h : ℂ)^(n+1) * conj a)) =
      (↑(h ^ (2*n+1)) : ℂ) * ((↑(n + 1 : ℝ) : ℂ) * (a * conj a) +
        (h : ℂ) * (b * conj a)) := by
    push_cast
    rw [show 2*n+1 = n+n+1 by omega]
    simp only [pow_add, pow_one]
    ring
  rw [hz]
  simp only [re_ofReal_mul, add_re, mul_conj, ofReal_re]
  unfold coeff
  ring

/-- Equation (31) including the remainder bound. The multiplicity is m = n + 1. -/
theorem lemma5_expansion {F B : ℂ → ℂ} {q₀ : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B q₀)
    (hfac : F =ᶠ[𝓝 q₀] fun z => (z - q₀) ^ (n + 1) * B z) :
    (fun h : ℝ => current F (q₀ + h) - 4 * (n + 1 : ℝ) * normSq (B q₀) * h^(2*n+1))
      =O[𝓝 0] (fun h : ℝ => h^(2*n+2)) := by
  have hd := (coeff_diff B q₀ n hB).isBigO_sub
  have hh := ((Asymptotics.isBigO_refl (fun h : ℝ => h ^ (2*n+1)) (𝓝 0)).mul hd).const_mul_left 4
  apply hh.congr'
  · filter_upwards [current_factor hB hfac] with h heq
    rw [heq]
    simp only [coeff, ofReal_zero, add_zero, zero_mul]
    ring
  · filter_upwards with h
    change h^(2*n+1) * (h-0) = h^(2*n+2)
    simp only [sub_zero]
    exact (pow_succ h (2*n+1)).symm

/-- The sign reversal in Lemma 5 on both sides of any finite-multiplicity zero. -/
theorem lemma5_sign {F B : ℂ → ℂ} {q₀ : ℂ} {n : ℕ}
    (hB : AnalyticAt ℂ B q₀) (hne : B q₀ ≠ 0)
    (hfac : F =ᶠ[𝓝 q₀] fun z => (z - q₀) ^ (n + 1) * B z) :
    ∀ᶠ h : ℝ in 𝓝 0, (h < 0 → current F (q₀ + h) < 0) ∧
      (0 < h → 0 < current F (q₀ + h)) := by
  have h0 : 0 < coeff B q₀ n 0 := by
    simp only [coeff, ofReal_zero, add_zero, zero_mul]
    exact mul_pos (by positivity) (normSq_pos.mpr hne)
  filter_upwards [current_factor hB hfac,
    (coeff_diff B q₀ n hB).continuousAt.tendsto.eventually (eventually_gt_nhds h0)] with h heq hpos
  rw [heq]
  constructor
  · intro hneg
    have hp : h ^ (2*n+1) < 0 := (odd_two_mul_add_one n).pow_neg hneg
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hp) hpos
  · intro hpos'
    exact mul_pos (mul_pos (by norm_num) (pow_pos hpos' _)) hpos

/-- With the manuscript's analyticity, strip localization, and evenness, statement 3
implies statement 1. Finite order of each zero follows from analyticity and a nonzero value. -/
theorem theorem6_three_implies_one (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F univ)
    (hnonzero : ∃ p, F p ≠ 0) (heven : ∀ q, F (-q) = F q)
    (hstrip : ∀ q, F q = 0 → q.re < 1 / 2)
    (hcurrent : ∀ q, InHalfStrip q → 0 ≤ current F q) :
    ∀ q : ℂ, F q = 0 → q.re = 0 := by
  obtain ⟨p, hp⟩ := hnonzero
  have noRight : ∀ q : ℂ, F q = 0 → ¬0 < q.re := by
    intro q hq hright
    have hnontrivial : ¬∀ᶠ z in 𝓝 q, F z = 0 := by
      intro hz
      exact hp (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ q) hz (mem_univ p))
    obtain ⟨m, B, hB, hne, hf⟩ :=
      (hF q (mem_univ q)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnontrivial
    change F =ᶠ[𝓝 q] (fun z => (z - q)^m * B z) at hf
    cases m with
    | zero => exact hne (by simpa [hq] using hf.eq_of_nhds.symm)
    | succ n =>
      have hsign := lemma5_sign hB hne hf
      have hleft : ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 := self_mem_nhdsWithin
      have hlow : ∀ᶠ h : ℝ in 𝓝 0, -q.re < h := eventually_gt_nhds (neg_lt_zero.mpr hright)
      obtain ⟨h, hs, hl, hh⟩ := ((hsign.filter_mono nhdsWithin_le_nhds).and
        ((hlow.filter_mono nhdsWithin_le_nhds).and hleft)).exists
      have hbound := hstrip q hq
      have hhstrip : InHalfStrip (q + (h : ℂ)) := by
        simp only [InHalfStrip, add_re, ofReal_re]
        constructor <;> linarith
      exact (not_lt_of_ge (hcurrent _ hhstrip)) (hs.1 hh)
  intro q hq
  have hright := noRight q hq
  have hm := noRight (-q) (by rwa [heven])
  simpa using le_antisymm (le_of_not_gt hright) (by simpa using le_of_not_gt hm : 0 ≤ q.re)

/-- The real part of the logarithmic derivative determines the sign of the current. -/
theorem current_from_log_derivative (a b : ℂ) (ha : a ≠ 0) :
    routeCurrent a b = 4 * normSq a * (b / a).re := by
  rw [equation_12, div_re, mul_re, conj_re, conj_im, ← add_div]
  field_simp [normSq_pos.mpr ha |>.ne']
  ring

/-- Under the paired series identity (33), the phase current is strictly positive
at any point with positive real part and nonzero function value. -/
theorem current_pos_of_paired_series {ι : Type*} [Nonempty ι]
    (F : ℂ → ℂ) (q : ℂ) (hq : 0 < q.re) (hF : F q ≠ 0)
    (γ : ι → ℝ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hseries : HasSum (fun i => (m i : ℝ) *
      (q.re / (q.re^2 + (q.im - γ i)^2) + q.re / (q.re^2 + (q.im + γ i)^2)))
      (deriv F q / F q).re) : 0 < current F q := by
  have hterm (i : ι) : 0 < (m i : ℝ) *
      (q.re / (q.re^2 + (q.im - γ i)^2) + q.re / (q.re^2 + (q.im + γ i)^2)) :=
    mul_pos (by exact_mod_cast hm i) (add_pos (div_pos hq (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos hq) (sq_nonneg _))) (div_pos hq (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos hq) (sq_nonneg _))))
  have hpos := hseries.summable.tsum_pos (fun i => (hterm i).le) _ (hterm (Classical.arbitrary ι))
  rw [hseries.tsum_eq] at hpos
  rw [current, current_from_log_derivative _ _ hF]
  exact mul_pos (mul_pos (by norm_num) (normSq_pos.mpr hF)) hpos


/-- Entire normalization of the manuscript's xi. The constant term fills the
removable singularities at s = 0 and s = 1 in the meromorphic formula. -/
def xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def centeredXi (q : ℂ) : ℂ := xi (1 / 2 + q)

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [xi, completedRiemannZeta_eq]
  field_simp [h0, sub_ne_zero.mpr h1.symm]
  ring

theorem xi_even (q : ℂ) : centeredXi (-q) = centeredXi q := by
  unfold centeredXi xi
  rw [show (1/2 : ℂ) + -q = 1 - (1/2 + q) by ring, completedRiemannZeta₀_one_sub]
  ring

theorem xi_analytic : AnalyticOnNhd ℂ centeredXi univ := by
  have hd : Differentiable ℂ xi := by
    unfold xi
    exact ((differentiable_const (1 : ℂ)).add ((differentiable_id.mul
      (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)).div_const 2
  exact fun q _ => (hd.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)).analyticAt q

theorem xi_right_bound (q : ℂ) (hq : centeredXi q = 0) : q.re < 1 / 2 := by
  by_contra! h
  let s : ℂ := 1/2 + q
  have hs : 1 ≤ s.re := by
    change 1 ≤ ((1 / 2 : ℂ) + q).re
    rw [add_re]
    norm_num
    linarith
  have h0 : s ≠ 0 := by
    intro H
    norm_num [H] at hs
  have h1 : s ≠ 1 := by
    intro H
    change xi s = 0 at hq
    norm_num [H, xi] at hq
  have hl : completedRiemannZeta s = 0 := by
    change xi s = 0 at hq
    rw [xi_eq_completed h0 h1] at hq
    simpa [h0, sub_ne_zero.mpr h1] using hq
  exact riemannZeta_ne_zero_of_one_le_re hs (by rw [riemannZeta_def_of_ne_zero h0, hl, zero_div])

/-- Equality between statement 1 for the actual centered xi and Mathlib's RH proposition. -/
theorem xi_confinement_iff_RH : (∀ q : ℂ, centeredXi q = 0 → q.re = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv h1
    have h0 : s ≠ 0 := by
      intro H
      norm_num [H, riemannZeta_zero] at hz
    have hgamma : Gammaℝ s ≠ 0 := by
      intro hg
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n =>
        apply htriv
        exact ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
    rw [riemannZeta_def_of_ne_zero h0] at hz
    have hl := (div_eq_zero_iff.mp hz).resolve_right hgamma
    have hx : centeredXi (s - 1/2) = 0 := by
      unfold centeredXi
      rw [show (1/2 : ℂ) + (s-1/2) = s by ring, xi_eq_completed h0 h1, hl]
      ring
    have hre := h _ hx
    rw [sub_re] at hre
    norm_num at hre
    linarith
  · intro h q hz
    have hi := xi_right_bound q hz
    have lo := xi_right_bound (-q) (by rwa [xi_even])
    rw [neg_re] at lo
    let s : ℂ := 1/2 + q
    have hre : s.re = 1/2 + q.re := by simp [s]
    have hpos : 0 < s.re := by linarith
    have hlt : s.re < 1 := by linarith
    have h0 : s ≠ 0 := fun H => by simp [H] at hpos
    have h1 : s ≠ 1 := fun H => by simp [H] at hlt
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hpos
      simp at hpos
      linarith [Nat.cast_nonneg (α := ℝ) n]
    change xi s = 0 at hz
    rw [xi_eq_completed h0 h1] at hz
    have hl : completedRiemannZeta s = 0 := by simpa [h0, sub_ne_zero.mpr h1] using hz
    have hr := h s (by rw [riemannZeta_def_of_ne_zero h0, hl, zero_div]) htriv h1
    linarith

/-- For the manuscript's actual F = xi(1/2 + q), statement 3 implies Mathlib's RH. -/
theorem xi_current_nonneg_implies_RH
    (h : ∀ q, InHalfStrip q → 0 ≤ current centeredXi q) : RiemannHypothesis := by
  apply xi_confinement_iff_RH.mp
  apply theorem6_three_implies_one centeredXi xi_analytic _ xi_even xi_right_bound h
  exact ⟨1 / 2, by norm_num [centeredXi, xi]⟩

/-- The normalized phase 2 share condition (statement 4) implies Mathlib's RH. -/
theorem xi_share_implies_RH
    (h : ∀ q, InHalfStrip q →
      0 < normSq (centeredXi q + deriv centeredXi q) + normSq (centeredXi q - deriv centeredXi q) →
      1 / 2 ≤ normSq (centeredXi q + deriv centeredXi q) /
        (normSq (centeredXi q + deriv centeredXi q) + normSq (centeredXi q - deriv centeredXi q))) :
    RiemannHypothesis :=
  xi_current_nonneg_implies_RH ((theorem6_three_iff_four centeredXi).mpr h)

end
end Wells.Current

#print axioms Wells.Current.equation_12
#print axioms Wells.Current.theorem6_three_iff_four
#print axioms Wells.Current.lemma5_expansion
#print axioms Wells.Current.lemma5_sign
#print axioms Wells.Current.theorem6_three_implies_one
#print axioms Wells.Current.current_pos_of_paired_series
#print axioms Wells.Current.xi_eq_completed
#print axioms Wells.Current.xi_confinement_iff_RH
#print axioms Wells.Current.xi_current_nonneg_implies_RH
#print axioms Wells.Current.xi_share_implies_RH
