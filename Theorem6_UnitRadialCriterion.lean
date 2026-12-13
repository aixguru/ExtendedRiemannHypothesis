module

public import Mathlib
public import Theorem6_Spacetime

@[expose] public section

/-! # The unit radial criterion in Theorem 6 of the Essential manuscript -/

open Complex
open Wells.XiHadamard Wells.CompletedReadout Wells.Spacetime

noncomputable section
namespace Wells.UnitRadialCriterion

/-- The signed derivative of the phase contrast per unit input distance. -/
def nu (p : Upper) : ℝ :=
  deriv (fun t : ℝ => contrast (p.1.1 + (t : ℂ) * (p.1.1 / (‖p.1.1‖ : ℂ)))) 0

private theorem norm_ne (p : Upper) : ‖p.1.1‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  intro he
  have hh := p.2
  simp [he] at hh

theorem reflection_identity (p : Upper) :
    (p.1.1 ^ 2).im = (multiplicity p.1 : ℝ) * p.1.1.im * ‖p.1.1‖ * nu p := by
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  rw [Wells.square_imaginary_part, nu, (unit_radial_contrast_rate p).deriv]
  field_simp [hm, norm_ne p] <;> ring

theorem reflected_unit_rate (p : Upper) : nu (mirrorUpper p) = -nu p := by
  have h (q : Upper) : nu q = verticalSpeed q * (q.1.1.re / ‖q.1.1‖) := by
    rw [nu, (unit_radial_contrast_rate q).deriv, verticalSpeed, (vertical_time_motion q).2.1]
  rw [h, h, mirror_vertical_speed]
  simp [mirrorUpper, Wells.reflect]
  ring

theorem paired_rates_cancel (p : Upper) : nu p + nu (mirrorUpper p) = 0 := by
  rw [reflected_unit_rate, add_neg_cancel]

theorem individual_unit_rate_iff_fixed (p : Upper) :
    nu p = 0 ↔ Wells.reflect p.1.1 = p.1.1 := by
  rw [Wells.reflection_fixed_iff, nu, (unit_radial_contrast_rate p).deriv]
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  simp [hm, norm_ne p]

theorem all_positive_unit_rates_zero_iff_RH :
    (∀ p : Upper, nu p = 0) ↔ RiemannHypothesis := by
  apply Iff.trans _ upper_confinement_iff_RH
  exact forall_congr' fun p => (individual_unit_rate_iff_fixed p).trans (Wells.reflection_fixed_iff _)

end Wells.UnitRadialCriterion
end

#print axioms Wells.UnitRadialCriterion.reflection_identity
#print axioms Wells.UnitRadialCriterion.reflected_unit_rate
#print axioms Wells.UnitRadialCriterion.paired_rates_cancel
#print axioms Wells.UnitRadialCriterion.individual_unit_rate_iff_fixed
#print axioms Wells.UnitRadialCriterion.all_positive_unit_rates_zero_iff_RH
