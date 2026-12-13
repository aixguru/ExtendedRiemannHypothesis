module

public import Mathlib
public import Theorem6_ContributionOrdering

@[expose] public section

/-! # The contribution test for the fixed Dedekind completion

The factor uses the field's absolute discriminant and its real and complex
infinite places. Its polynomial prefactor agrees with the manuscript for ℚ.
-/

open Complex Filter Set NumberField NumberField.InfinitePlace
open scoped Topology ComplexConjugate
open Wells.Current Wells.DedekindGerms Wells.FiveD4NumberFields
open Wells.ForwardRateCheck

noncomputable section
namespace Wells.FixedCompletion

variable (K : Type*) [Field K] [NumberField K]

def factor (s : ℂ) : ℂ :=
  s * (s-1) / 2 * ((discr K).natAbs : ℂ)^(s/2) *
    (Gammaℝ s)^(nrRealPlaces K) * (Gammaℂ s)^(nrComplexPlaces K)

def completed (Z : ℂ → ℂ) (s : ℂ) : ℂ := factor K s * Z s

private theorem rational_span_norm (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  let e := Rat.ringOfIntegersEquiv
  let b : Module.Basis (Fin 1) ℤ (𝓞 ℚ) :=
    (Module.Basis.singleton (Fin 1) ℤ).map e.toAddEquiv.toIntLinearEquiv.symm
  have h : algebraMap ℤ (𝓞 ℚ) (e a) = a := by
    apply e.injective
    exact map_intCast e (e a)
  rw [Ideal.absNorm_span_singleton]
  have hn := Algebra.norm_algebraMap_of_basis b (e a)
  rw [h,Fintype.card_fin,pow_one] at hn
  rw [hn]

private def rationalIdeal (n : ℕ) : NonzeroIdeal ℚ :=
  ⟨Ideal.span {((n+1 : ℕ):𝓞 ℚ)}, fun e => (by exact_mod_cast Nat.succ_ne_zero n : ((n+1:ℕ):𝓞 ℚ) ≠ 0)
    (Ideal.span_singleton_eq_bot.mp e)⟩

private theorem rationalIdeal_norm (n : ℕ) : Ideal.absNorm (rationalIdeal n).1 = n+1 := by
  change Ideal.absNorm (Ideal.span {((n+1 : ℕ):𝓞 ℚ)}) = n+1
  rw [rational_span_norm,map_natCast,Int.natAbs_natCast]

private theorem rational_ideals_bijective : Function.Bijective rationalIdeal := by
  constructor
  · intro n m he
    have hn := congrArg (fun a : NonzeroIdeal ℚ => Ideal.absNorm a.1) he
    change Ideal.absNorm (rationalIdeal n).1 = Ideal.absNorm (rationalIdeal m).1 at hn
    rw [rationalIdeal_norm,rationalIdeal_norm] at hn
    omega
  · intro A
    let e := Rat.ringOfIntegersEquiv
    letI : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
    let g := Submodule.IsPrincipal.generator A.1
    have hgen : Ideal.span {g} = A.1 := Ideal.span_singleton_generator _
    have hg : (e g).natAbs = Ideal.absNorm A.1 := (rational_span_norm g).symm.trans (congrArg Ideal.absNorm hgen)
    have hn : Ideal.absNorm A.1 ≠ 0 := fun h => A.2 (Ideal.absNorm_eq_zero_iff.mp h)
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨n,Subtype.ext ?_⟩
    change Ideal.span {((n+1 : ℕ):𝓞 ℚ)} = A.1
    have hcast : ((n+1:ℕ):𝓞 ℚ) = (Ideal.absNorm A.1 : 𝓞 ℚ) := by exact_mod_cast he.symm
    apply le_antisymm
    · rw [hcast]
      exact Ideal.span_singleton_absNorm_le _
    · rw [← hgen,Ideal.span_singleton_le_span_singleton,hcast,← map_dvd_iff e,map_natCast]
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast,hg]

/-- The general arithmetic input specializes to Mathlib's actual Riemann zeta. -/
theorem riemann_zeta_is_rational_continuation : IsContinuation ℚ riemannZeta := by
  constructor
  · exact fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  · intro s hs
    let e := Equiv.ofBijective rationalIdeal rational_ideals_bijective
    apply e.hasSum_iff.mp
    have he : (fun I : NonzeroIdeal ℚ => idealTerm ℚ I s) ∘ e = fun n : ℕ => 1/((n:ℂ)+1)^s := by
      funext n
      change idealTerm ℚ (rationalIdeal n) s = _
      rw [idealTerm,rationalIdeal_norm,Nat.cast_add,Nat.cast_one,cpow_neg,one_div]
    rw [he,zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    apply Summable.hasSum
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)

private theorem analytic_gammaR {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hf := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  change AnalyticAt ℂ (fun u => ((Gammaℝ u)⁻¹)⁻¹) s at hf
  simpa only [inv_inv] using hf

private theorem analytic_gammaC {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℂ s := by
  have h₁ : 0 < (s+1).re := by simp only [add_re,one_re]; linarith
  have h₀ : AnalyticAt ℂ (fun u : ℂ => u + 1) s := analyticAt_id.add analyticAt_const
  have hf := (analytic_gammaR hs).mul ((analytic_gammaR h₁).comp (f := fun u : ℂ => u+1) h₀)
  have he : Gammaℂ = fun u => Gammaℝ u * Gammaℝ (u+1) := funext (fun u => (Gammaℝ_mul_Gammaℝ_add_one u).symm)
  rw [he]
  exact hf

theorem factor_on_strip {s : ℂ} (hs : s ∈ strip) : AnalyticAt ℂ (factor K) s ∧ factor K s ≠ 0 := by
  have h₀ : s ≠ 0 := fun e => (ne_of_gt hs.1) (by simp [e])
  have h₁ : s - 1 ≠ 0 := sub_ne_zero.mpr (fun e => (ne_of_lt hs.2) (by simp [e]))
  have hdn : (discr K).natAbs ≠ 0 := fun h => discr_ne_zero K (Int.natAbs_eq_zero.mp h)
  have hd : ((discr K).natAbs : ℂ) ≠ 0 := by exact_mod_cast hdn
  have hda : Differentiable ℂ (fun u : ℂ => ((discr K).natAbs : ℂ)^(u/2)) :=
    fun _ => (differentiableAt_id.div_const (2:ℂ)).const_cpow (Or.inl hd)
  have hp : AnalyticAt ℂ (fun u : ℂ => u * (u-1)/2) s :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).div analyticAt_const (by norm_num)
  have hR := Gammaℝ_ne_zero_of_re_pos hs.1
  have hC : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero hR (Gammaℝ_ne_zero_of_re_pos (by simp only [add_re,one_re]; linarith [hs.1]))
  constructor
  · exact ((hp.mul (hda.analyticAt s)).mul ((analytic_gammaR hs.1).pow _)).mul ((analytic_gammaC hs.1).pow _)
  · unfold factor
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h₀ h₁) (by norm_num))
      (cpow_ne_zero_iff.mpr (Or.inl hd))) (pow_ne_zero _ hR)) (pow_ne_zero _ hC)

/-- For ℚ the fixed expression is the very same ξ used by the Pascal rows. -/
theorem rational_completion_eq_xi {s : ℂ} (hs : s ∈ strip) : completed ℚ riemannZeta s = xi s := by
  have h₀ : s ≠ 0 := fun e => (ne_of_gt hs.1) (by simp [e])
  have h₁ : s ≠ 1 := fun e => (ne_of_lt hs.2) (by simp [e])
  have hr := nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  have hc := nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  rw [completed,factor,NumberField.discr_rat,hr,hc,xi_eq_completed h₀ h₁,
    riemannZeta_def_of_ne_zero h₀]
  simp only [Int.natAbs_one,Nat.cast_one,one_cpow,pow_one,pow_zero,mul_one]
  have hg := Gammaℝ_ne_zero_of_re_pos hs.1
  field_simp [hg] <;> ring

theorem fixed_completion_same_zeros {Z : ℂ → ℂ} {s : ℂ} (hs : s ∈ strip) :
    completed K Z s = 0 ↔ Z s = 0 := by
  simp [completed,mul_eq_zero,(factor_on_strip K hs).2]

theorem fixed_completion_same_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ∈ strip) (hz : Z s = 0) : rates (completed K Z) s = rates Z s := by
  have h₁ : s ≠ 1 := fun e => (ne_of_lt hs.2) (by simp [e])
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ h₁
  have hc := factor_on_strip K hs
  exact completion_preserves_rates (multiplicity_pos K hZ h₁ hz) hB hb hf hc.1 hc.2

private theorem gammaR_conjugate (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have h₂ : conj (2:ℂ) = (2:ℂ) := by simpa only [ofReal_ofNat] using conj_ofReal (2:ℝ)
  have ha : conj (s/2) = conj s/2 := by rw [map_div₀,h₂]
  have hb : conj (-s/2) = -conj s/2 := by rw [map_div₀,map_neg,h₂]
  have hp : (Real.pi : ℂ) ^ (-conj s/2) = conj ((Real.pi : ℂ)^(-s/2)) := by
    rw [← hb,cpow_conj _ _ hπ,conj_ofReal]
  simp only [Gammaℝ_def,map_mul,← Gamma_conj,ha,hp]

private theorem gammaC_conjugate (s : ℂ) : Gammaℂ (conj s) = conj (Gammaℂ s) := by
  have h₁ : conj (s+1) = conj s+1 := by simp
  rw [← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one,map_mul,
    gammaR_conjugate,← h₁,gammaR_conjugate]

theorem fixed_completion_conjugation {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ} (hs : s ∈ strip) :
    completed K Z (conj s) = conj (completed K Z s) := by
  have h₁ : s ≠ 1 := fun e => (ne_of_lt hs.2) (by simp [e])
  have harg : ((discr K).natAbs : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_pos.ne
  have h₂ : conj (2:ℂ) = (2:ℂ) := by simpa only [ofReal_ofNat] using conj_ofReal (2:ℝ)
  have ha : conj (s/2) = conj s/2 := by rw [map_div₀,h₂]
  have hd : ((discr K).natAbs : ℂ) ^ (conj s/2) = conj (((discr K).natAbs : ℂ)^(s/2)) := by
    rw [← ha,cpow_conj _ _ harg,map_natCast]
  simp only [completed,factor,conjugation_of_ideal_series K hZ h₁,map_mul,map_div₀,map_sub,map_one,h₂,map_pow,
    ← gammaR_conjugate,← gammaC_conjugate,hd]

/-- The test from (33e), with the completion fixed by the arithmetic of K. -/
theorem fixed_completion_rational_sign_implies_rates {Z : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hord : ∀ a b : ℚ, 0 < a → a < 1 → 0 < b →
      0 ≤ outward (completed K Z) (rationalPoint (a,b))) : RateCriterion Z :=
  all_heights_from_positive_rational_tests K hZ (fun _ hs => factor_on_strip K hs) hord

end Wells.FixedCompletion
end

#print axioms Wells.FixedCompletion.factor_on_strip
#print axioms Wells.FixedCompletion.riemann_zeta_is_rational_continuation
#print axioms Wells.FixedCompletion.rational_completion_eq_xi
#print axioms Wells.FixedCompletion.fixed_completion_same_zeros
#print axioms Wells.FixedCompletion.fixed_completion_same_rates
#print axioms Wells.FixedCompletion.fixed_completion_conjugation
#print axioms Wells.FixedCompletion.fixed_completion_rational_sign_implies_rates
