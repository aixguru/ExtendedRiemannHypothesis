module

public import Mathlib
public import Theorem6_PhaseHalfTurn
public import Theorem6_HeightShift

@[expose] public section

/-! # Exact returns of the two completed shares and the first nonconstant Pascal–Hasse row
The observation point varies radially around an actual zero of the centered xi function.
At the first nonconstant row the single nonconstant Dirichlet mode can be recovered exactly.
-/
open Complex Filter Set
open scoped Topology ComplexConjugate
open Wells.Current Wells.InitialState Wells.XiHadamard Wells.XiReflection
open Wells.PhaseHalfTurn Wells.HeightShift

noncomputable section
namespace Wells.RadialReturn

def shares (z : ℂ) : ℝ × ℝ :=
  (phaseTwo (centeredXi z) (deriv centeredXi z), phaseSix (centeredXi z) (deriv centeredXi z))

private theorem horizontal (q : ℂ) :
    HasDerivAt (fun t : ℝ => centeredXi (q+t)) (deriv centeredXi q) 0 := by
  have hadd : HasDerivAt (fun u : ℂ => q+u) 1 (0:ℂ) := (hasDerivAt_id _).const_add q
  have hc : HasDerivAt (fun u : ℂ => centeredXi (q+u)) (deriv centeredXi q) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      ((xi_analytic (q+0) (mem_univ _)).differentiableAt.hasDerivAt.comp 0 hadd)
  have hc' : HasDerivAt (fun u : ℂ => centeredXi (q+u)) (deriv centeredXi q) ((0:ℝ):ℂ) := by
    simpa using hc
  exact hc'.comp_ofReal

theorem derivative_conjugate (q : ℂ) : deriv centeredXi (conj q) = conj (deriv centeredXi q) := by
  apply (horizontal (conj q)).unique
  simpa only [Complex.star_def, ← centeredXi_conj, map_add, conj_ofReal] using (horizontal q).star

/-- At every point of the centered critical line, the two route energies agree. -/
theorem critical_line_equal_energies (z : ℂ) (hx : z.re = 0) :
    normSq (centeredXi z + deriv centeredXi z) = normSq (centeredXi z - deriv centeredXi z) := by
  have hz := (half_turn_eq_conjugate_iff z).mpr hx
  have hF : conj (centeredXi z) = centeredXi z := by rw [← centeredXi_conj, ← hz, xi_even]
  have hF' : conj (deriv centeredXi z) = -deriv centeredXi z := by
    have h := congrArg Prod.fst (half_turn_swaps_routes z)
    change centeredXi (-z) + deriv centeredXi (-z) = centeredXi z - deriv centeredXi z at h
    rw [xi_even, sub_eq_add_neg] at h
    rw [← derivative_conjugate, ← hz, add_left_cancel h]
  calc
    _ = normSq (conj (centeredXi z + deriv centeredXi z)) := (normSq_conj _).symm
    _ = _ := by rw [map_add, hF, hF', sub_eq_add_neg]

private theorem halves_on_line (z : ℂ) (hx : z.re = 0) (hn : (shares z).1 ≠ 0) :
    shares z = (1/2,1/2) := by
  have he := critical_line_equal_energies z hx
  let e := normSq (centeredXi z + deriv centeredXi z)
  have hs : shares z = (e/(e+e), e/(e+e)) := by simp [shares, phaseTwo, phaseSix, ← he, e]
  rw [hs] at hn ⊢
  have hne : e ≠ 0 := by intro h; simp [h] at hn
  have hhalf : e/(e+e) = 1/2 := by
    have hee : e+e ≠ 0 := by intro h; apply hne; linarith
    field_simp [hee] <;> ring
  rw [hhalf]

private theorem noncentral_zero (p : Zero) : p.1 ≠ 0 := by
  intro h
  exact centeredXi_real_ne_zero 0 (by simpa [h] using p.2)

private theorem steps_punctured (t : ℕ → ℝ) (hlim : Tendsto t atTop (𝓝 0))
    (hn : ∀ n, t n ≠ 0) : Tendsto t atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hn⟩

private theorem ray_punctured (p : Zero) (t : ℕ → ℝ) (hlim : Tendsto t atTop (𝓝 0))
    (hn : ∀ n, t n ≠ 0) :
    Tendsto (fun n => p.1 + (t n : ℂ)*p.1) atTop (𝓝[≠] p.1) := by
  have ht := (continuous_ofReal.tendsto (0:ℝ)).comp hlim
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds (x := p.1)).add (ht.mul_const p.1)
  · exact Eventually.of_forall fun n => by
      change p.1 + (t n : ℂ)*p.1 ≠ p.1
      simpa using mul_ne_zero (ofReal_ne_zero.mpr (hn n)) (noncentral_zero p)

/-- At an on-line zero all sufficiently close nonzero radial samples in any such
sequence have two exactly equal half-shares, including in the multiple-zero case. -/
theorem eventually_halves_on_line (p : Zero) (hx : p.1.re = 0)
    (t : ℕ → ℝ) (hlim : Tendsto t atTop (𝓝 0)) (hn : ∀ n, t n ≠ 0) :
    ∀ᶠ n in atTop, shares (p.1 + (t n : ℂ)*p.1) = (1/2,1/2) := by
  have hs := (xi_both_shares_tend_to_half p).comp (ray_punctured p t hlim hn)
  have hfst := (continuous_fst.tendsto ((1/2,1/2) : ℝ × ℝ)).comp hs
  filter_upwards [hfst.eventually_ne (by norm_num : (1/2 : ℝ) ≠ 0)] with n hneq
  exact halves_on_line _ (by simp [add_re, re_ofReal_mul, hx]) hneq

/-- Exact return along infinitely many distinct-scale samples converging to a zero
characterizes that zero's location. A prescribed sequence of nonzero steps suffices. -/
theorem recurring_halves_iff_on_line (p : Zero) (t : ℕ → ℝ) (hlim : Tendsto t atTop (𝓝 0))
    (hn : ∀ n, t n ≠ 0) :
    (∃ᶠ n in atTop, shares (p.1 + (t n : ℂ)*p.1) = (1/2,1/2)) ↔ p.1.re = 0 := by
  constructor
  · intro h
    by_contra hne
    have hl := (xi_halves_and_radial_limit p).2.comp (steps_punctured t hlim hn)
    have hx : p.1.re / (multiplicity p : ℝ) ≠ 0 := div_ne_zero hne (by exact_mod_cast (mult_pos p).ne')
    obtain ⟨n,he,hd⟩ := (h.and_eventually (hl.eventually_ne hx)).exists
    apply hd
    change imbalance _ _ / t n = 0
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change phaseTwo _ _ = 1/2 at h1
    change phaseSix _ _ = 1/2 at h2
    rw [imbalance,h1,h2,sub_self,zero_div,zero_div]
  · intro hx
    exact (eventually_halves_on_line p hx t hlim hn).frequently

/-- A positive displacement sampler requiring only infinitely many exact returns. -/
theorem recurring_halves_iff_RH :
    (∀ p : Zero, ∃ᶠ n : ℕ in atTop,
      shares (p.1 + ((1/((n:ℝ)+1) : ℝ) : ℂ)*p.1) = (1/2,1/2)) ↔ RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  have H (p : Zero) := recurring_halves_iff_on_line p (fun n : ℕ => 1/((n:ℝ)+1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity)
  exact ⟨fun h q hq => (H ⟨q,hq⟩).mp (h ⟨q,hq⟩), fun h p => (H p).mpr (h p.1 p.2)⟩

/-- Remove the constant mode from row 1. The result is exactly 2^(−s). -/
def rowSignal (q : ℂ) := 1 - 4*row 1 (1/2+q)

theorem row_signal_value (q : ℂ) : rowSignal q = (2:ℂ)^(-(1/2+q)) := by
  rw [rowSignal, row1]
  have he : mode 1 (1/2+q) = (2:ℂ)^(-(1/2+q)) := by norm_num [mode]
  rw [he]
  ring

theorem row_signal_power (q : ℂ) : normSq (rowSignal q) = (2:ℝ)^(-1-2*q.re) := by
  rw [normSq_eq_norm_sq, row_signal_value]
  have he := norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) (-(1/2+q))
  rw [show ‖(2:ℂ)^(-(1/2+q))‖ = (2:ℝ)^(-(1/2+q)).re by simpa using he]
  rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  simp only [neg_re, add_re, div_ofNat_re, one_re]
  ring

/-- The two unnormalized powers have fixed product at every displacement and height. -/
theorem opposite_row_product (q : ℂ) :
    normSq (rowSignal q)*normSq (rowSignal (-q)) = 1/4 := by
  rw [row_signal_power, row_signal_power, neg_re, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  rw [show -1-2*q.re+(-1-2*(-q.re)) = (-2:ℝ) by ring]
  norm_num [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]

theorem equal_row_powers_iff (q : ℂ) :
    normSq (rowSignal q) = normSq (rowSignal (-q)) ↔ q.re = 0 := by
  rw [row_signal_power, row_signal_power, neg_re, Real.rpow_right_inj (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem row_power_half_iff (q : ℂ) : normSq (rowSignal q) = 1/2 ↔ q.re = 0 := by
  rw [row_signal_power, show (1/2:ℝ) = (2:ℝ)^(-1:ℝ) by norm_num,
    Real.rpow_right_inj (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem row_symmetry_iff_recurring (p : Zero) (t : ℕ → ℝ)
    (hlim : Tendsto t atTop (𝓝 0)) (hn : ∀ n, t n ≠ 0) :
    normSq (rowSignal p.1) = normSq (rowSignal (-p.1)) ↔
      (∃ᶠ n in atTop, shares (p.1+(t n : ℂ)*p.1) = (1/2,1/2)) :=
  (equal_row_powers_iff p.1).trans (recurring_halves_iff_on_line p t hlim hn).symm

/-- The two same-height powers are also the powers at the two rotated inputs. -/
theorem same_height_power (q : ℂ) : normSq (rowSignal (Wells.reflect q)) = normSq (rowSignal (-q)) := by
  simp only [row_signal_power, Wells.reflect, neg_re, conj_re]

/-- Extract the oriented value in (31a) from the first nonconstant Pascal row. -/
theorem row_log_reflection (q : ℂ) :
    (q^2).im = q.im * (Real.log (normSq (rowSignal (Wells.reflect q))) -
      Real.log (normSq (rowSignal q))) / (2*Real.log 2) := by
  have hn : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [same_height_power, Wells.square_imaginary_part, row_signal_power, row_signal_power, neg_re,
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  field_simp [hn] <;> ring

/-- Identity (31a) using only the representative heights, multiplicities and
the two first-row readings. It holds through every real height bound. -/
theorem reflection_energy_from_row (T : ℝ) : energy T =
    2*∑ q ∈ representatives T, weight q * (q.im *
      (Real.log (normSq (rowSignal (Wells.reflect q))) -
       Real.log (normSq (rowSignal q))) / (2*Real.log 2))^2 := by
  unfold energy Wells.reflectionSum
  simp_rw [← row_log_reflection]

/-- The analytic remainder after Hasse rows 0 and 1, before completion.
Equation (19) identifies eta with the full row sum in the critical strip. -/
def etaTailTwo (q : ℂ) : ℂ :=
  let s := 1/2+q
  (1-(2:ℂ)^(1-s))*riemannZeta s - 1/2 - row 1 s

theorem zeta_vanishes (p : Zero) : riemannZeta (1/2+p.1) = 0 := by
  let s := 1/2+p.1
  have hy : p.1.im ≠ 0 := by
    intro h
    have hr : (p.1.re : ℂ) = p.1 := Complex.ext rfl (by simp [h])
    exact centeredXi_real_ne_zero p.1.re (hr ▸ p.2)
  have hs : s.im = p.1.im := by simp [s, div_ofNat_im]
  have h0 : s ≠ 0 := fun h => hy (by rw [← hs,h]; rfl)
  have h1 : s ≠ 1 := fun h => hy (by rw [← hs,h]; rfl)
  have hz : xi s = 0 := p.2
  rw [xi_eq_completed h0 h1] at hz
  have hc : completedRiemannZeta s = 0 := by simpa [h0, sub_ne_zero.mpr h1] using hz
  change riemannZeta s = 0
  rw [riemannZeta_def_of_ne_zero h0, hc, zero_div]

/-- At an actual zero the full remaining tail accounts for every contribution
beyond the first two rows. This is an identity in the complex amplitudes. -/
theorem tail_at_zero (p : Zero) : 4*etaTailTwo p.1 = rowSignal p.1 - 3 := by
  rw [etaTailTwo, zeta_vanishes, mul_zero, rowSignal]
  ring

private def mirroredZero (p : Zero) : Zero :=
  ⟨Wells.reflect p.1, by
    rw [Wells.reflect, xi_even, centeredXi_conj, p.2, map_zero]⟩

/-- Exact equality of the remaining complex tails at a zero and its same-height
partner would force that zero to be fixed by reflection. -/
theorem mirrored_tail_equal_iff (p : Zero) :
    etaTailTwo (Wells.reflect p.1) = etaTailTwo p.1 ↔ p.1.re = 0 := by
  constructor
  · intro ht
    have hr := tail_at_zero (mirroredZero p)
    change 4*etaTailTwo (Wells.reflect p.1) = rowSignal (Wells.reflect p.1) - 3 at hr
    rw [ht, tail_at_zero] at hr
    have hs : rowSignal p.1 = rowSignal (Wells.reflect p.1) := by linear_combination hr
    exact (equal_row_powers_iff p.1).mp ((congrArg normSq hs).trans (same_height_power p.1))
  · intro hx
    rw [(Wells.reflection_fixed_iff p.1).mpr hx]

end Wells.RadialReturn
end

#print axioms Wells.RadialReturn.critical_line_equal_energies
#print axioms Wells.RadialReturn.eventually_halves_on_line
#print axioms Wells.RadialReturn.recurring_halves_iff_on_line
#print axioms Wells.RadialReturn.recurring_halves_iff_RH
#print axioms Wells.RadialReturn.row_signal_value
#print axioms Wells.RadialReturn.row_signal_power
#print axioms Wells.RadialReturn.opposite_row_product
#print axioms Wells.RadialReturn.equal_row_powers_iff
#print axioms Wells.RadialReturn.row_power_half_iff
#print axioms Wells.RadialReturn.row_symmetry_iff_recurring
#print axioms Wells.RadialReturn.same_height_power
#print axioms Wells.RadialReturn.row_log_reflection
#print axioms Wells.RadialReturn.reflection_energy_from_row
#print axioms Wells.RadialReturn.tail_at_zero
#print axioms Wells.RadialReturn.mirrored_tail_equal_iff
