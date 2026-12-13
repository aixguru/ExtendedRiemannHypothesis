module

public import Mathlib

@[expose] public section

/-! # The analytic input to the number-field contribution criterion

A continuation is specified by holomorphy off 1 and the convergent absolute-ideal-norm
series on the open half-plane Re s > 1. Values at the pole never enter the argument.
The unit ideal supplies the nonzero value used to rule out identically zero germs.
-/

open Complex Filter Set
open scoped Topology NumberField

noncomputable section
namespace Wells.DedekindGerms

variable (K : Type*) [Field K] [NumberField K]

abbrev NonzeroIdeal := {I : Ideal (𝓞 K) // I ≠ ⊥}

/-- The term of the defining Dedekind series indexed by a nonzero integral ideal. -/
def idealTerm (I : NonzeroIdeal K) (s : ℂ) : ℂ :=
  (Ideal.absNorm I.1 : ℂ) ^ (-s)

/-- The ordinary analytic continuation of the ideal-norm series, specified on its domain. -/
structure IsContinuation (Z : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ)
  series : ∀ s : ℂ, 1 < s.re → HasSum (fun I : NonzeroIdeal K => idealTerm K I s) (Z s)

private theorem punctured_plane_connected : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected

/-- The two defining properties determine every value away from the pole. -/
theorem continuation_unique {Z W : ℂ → ℂ} (hZ : IsContinuation K Z) (hW : IsContinuation K W) :
    EqOn Z W ({1}ᶜ : Set ℂ) := by
  apply (hZ.holomorphic.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hW.holomorphic.analyticOnNhd isOpen_compl_singleton) punctured_plane_connected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
    (by norm_num : 1 < (2 : ℂ).re)] with s hs
  exact (hZ.series s hs).unique (hW.series s hs)

/-- At s = 2 every summand is nonnegative and the unit ideal contributes one. -/
theorem one_le_re_at_two {Z : ℂ → ℂ} (hZ : IsContinuation K Z) : 1 ≤ (Z 2).re := by
  let unitIdeal : NonzeroIdeal K := ⟨⊤, top_ne_bot⟩
  have termRe (I : NonzeroIdeal K) :
      (idealTerm K I 2).re = ((Ideal.absNorm I.1 : ℝ) ^ 2)⁻¹ := by
    rw [idealTerm, cpow_neg, cpow_two]
    change ((((Ideal.absNorm I.1 : ℝ) : ℂ)^2)⁻¹).re = _
    rw [← ofReal_pow, ← ofReal_inv, ofReal_re]
  have ht := Complex.hasSum_re (hZ.series 2 (by norm_num))
  have hle := sum_le_hasSum ({unitIdeal} : Finset (NonzeroIdeal K))
    (fun I _ => show 0 ≤ (idealTerm K I 2).re by rw [termRe]; positivity) ht
  simpa [termRe, unitIdeal] using hle

theorem nonzero_germ {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ} (hs : s ≠ 1) :
    ¬ (Z =ᶠ[𝓝 s] 0) := by
  intro h
  have ha := hZ.holomorphic.analyticOnNhd isOpen_compl_singleton
  have allZero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero punctured_plane_connected hs h
  have hz : Z 2 = 0 := allZero (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  have hpos := one_le_re_at_two K hZ
  norm_num [hz] at hpos

/-- Exact finite multiplicity of the analytic germ; a proof argument only excludes the pole. -/
def multiplicity {Z : ℂ → ℂ} (hZ : IsContinuation K Z) (s : ℂ) (hs : s ≠ 1) : ℕ :=
  analyticOrderNatAt Z s

theorem local_factor {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ} (hs : s ≠ 1) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B s ∧ B s ≠ 0 ∧
      Z =ᶠ[𝓝 s] fun u => (u-s)^(multiplicity K hZ s hs) * B u := by
  let a := (hZ.holomorphic.analyticOnNhd isOpen_compl_singleton) s hs
  have hn : analyticOrderAt Z s ≠ ⊤ :=
    fun h => nonzero_germ K hZ hs (analyticOrderAt_eq_top.mp h)
  simpa only [multiplicity, smul_eq_mul] using a.analyticOrderAt_ne_top.mp hn

theorem multiplicity_pos {Z : ℂ → ℂ} (hZ : IsContinuation K Z) {s : ℂ}
    (hs : s ≠ 1) (hz : Z s = 0) : 0 < multiplicity K hZ s hs := by
  obtain ⟨B, _, hb, hf⟩ := local_factor K hZ hs
  by_contra! h
  have hm := Nat.eq_zero_of_le_zero h
  exact hb (by simpa [hz,hm] using hf.self_of_nhds.symm)

end Wells.DedekindGerms
end
