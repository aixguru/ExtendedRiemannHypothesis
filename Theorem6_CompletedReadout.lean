module

public import Mathlib
public import Theorem6_SphericalObserver

@[expose] public section

/-! # The Price–Edge display driven by the two completed route energies
The input is the analytic energy pair of §106. The two opposed signed
lifts below use the same continuous phase address as the indicator.
-/
open Complex Filter Set
open scoped Topology BigOperators ComplexConjugate
open Wells.Current Wells.Product Wells.XiHadamard Wells.XiReflection
open Wells.InitialState Wells.PhaseHalfTurn Wells.SphericalObserver
noncomputable section
namespace Wells.CompletedReadout

def total (q : ℂ) := energyTwo q + energySix q
def contrast (q : ℂ) := current centeredXi q / total q

/-- The common factor at a multiple zero is removed in the limiting shares.
The contrast is zero there, agreeing with that continuation. -/
theorem contrast_at_zero (p : Zero) : contrast p.1=0 := by
  simp [contrast,current,routeCurrent,p.2]

theorem bound_contrast (q : ℂ) : -1≤contrast q ∧ contrast q≤1 := by
  have h₁ : 0≤energyTwo q := normSq_nonneg _
  have h₂ : 0≤energySix q := normSq_nonneg _
  have he : contrast q = (energyTwo q-energySix q)/(energyTwo q+energySix q) := rfl
  rw [he]
  by_cases h : energyTwo q+energySix q=0
  · simp [h]
  have hp : 0<energyTwo q+energySix q := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm h)
  constructor
  · apply (le_div_iff₀ hp).2;linarith
  · apply (div_le_iff₀ hp).2;linarith

theorem completed_bisector (q : ℂ) (h : 0<total q) :
    current centeredXi q = 2 * total q * (energyTwo q/total q-1/2) := by
  change energyTwo q-energySix q = _
  field_simp [h.ne']
  unfold total
  ring

theorem contrast_eq_imbalance (q : ℂ) :
    contrast q=2*imbalance (centeredXi q) (deriv centeredXi q) := by
  simp only [contrast,total,energyTwo,energySix,current,routeCurrent,imbalance,phaseTwo,phaseSix,← sub_div]
  ring

/-- b=2 and b=6 select the opposed positions of the indicator's eight-phase display. -/
def address (b : ℝ) (q : ℂ) := b-(4/Real.pi)*Real.arctan (contrast q)

theorem at_center (b : ℝ) (q : ℂ) : address b q=b ↔ current centeredXi q=0 := by
  have h₁ : 0≤energyTwo q := normSq_nonneg _
  have h₂ : 0≤energySix q := normSq_nonneg _
  have hh : current centeredXi q=energyTwo q-energySix q := rfl
  have ha : Real.arctan (contrast q)=0 ↔ contrast q=0 := by
    rw [←Real.arctan_zero, Real.arctan_injective.eq_iff,Real.arctan_zero]
  have hc : contrast q=0 ↔ current centeredXi q=0 := by
    rw [contrast,div_eq_zero_iff]
    constructor
    · rintro (h|h)
      · exact h
      · rw [total] at h;rw [hh];linarith
    · exact Or.inl
  rw [address]
  have hp : 0<4/Real.pi := by positivity
  constructor
  · intro h
    apply hc.mp
    apply ha.mp
    exact (mul_eq_zero.mp (by linarith : (4/Real.pi)*Real.arctan (contrast q)=0)).resolve_left hp.ne'
  · intro h;rw [ha.mpr (hc.mpr h)];ring

theorem critical_line_at_center (b : ℝ) (q : ℂ) (h : q.re=0) : address b q=b := by
  apply (at_center b q).2
  exact sub_eq_zero.mpr (Wells.RadialReturn.critical_line_equal_energies q h)

private theorem display_raw (r : ℝ) (hr : -1≤r ∧ r≤1) :
    signedDisplay (2-4/Real.pi*Real.arctan r) = ((1+r)/2,-((1-r)/2)) := by
  let t := Real.arctan r
  let a := Real.sqrt 2/2 * Real.cos t
  have ha : 0<a := mul_pos (by positivity) (Real.cos_arctan_pos r)
  have hs : Real.sin t = r*Real.cos t := by
    have hh := Real.tan_arctan r
    rw [Real.tan_eq_sin_div_cos] at hh
    exact (div_eq_iff (Real.cos_arctan_pos r).ne').mp hh
  have he : (1+(2-4/Real.pi*Real.arctan r))*Real.pi/4 = (Real.pi-Real.pi/4)-t := by
    dsimp [t];field_simp [Real.pi_ne_zero];ring
  have A : Real.sin ((Real.pi-Real.pi/4)-t)=a*(1+r) := by
    rw [Real.sin_sub,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_four,Real.cos_pi_div_four,hs]
    unfold a;ring
  have B : Real.cos ((Real.pi-Real.pi/4)-t)= -(a*(1-r)) := by
    rw [Real.cos_sub,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_four,Real.cos_pi_div_four,hs]
    unfold a;ring
  have hA : 0≤a*(1+r) := mul_nonneg ha.le (by linarith [hr.1])
  have hB : 0≤a*(1-r) := mul_nonneg ha.le (by linarith [hr.2])
  rw [signedDisplay,he,A,B,abs_neg,abs_of_nonneg hA,abs_of_nonneg hB,
    show a*(1+r)+a*(1-r)=2*a by ring]
  apply Prod.ext <;> dsimp <;> field_simp [ha.ne'] <;> ring

private theorem display_shift (k : ℝ) :
    signedDisplay (k+4) = (-(signedDisplay k).1,-(signedDisplay k).2) := by
  simp only [signedDisplay,show (1+(k+4))*Real.pi/4 = (1+k)*Real.pi/4+Real.pi by ring,
    Real.sin_add_pi,Real.cos_add_pi,abs_neg,neg_div]

/-- Both signed pole displays agree with the normalized actual completed energies,
at every input with a nonzero measured total. -/
theorem indicator_reads_completed (q : ℂ) (h : 0<total q) :
    signedDisplay (address 2 q)=(energyTwo q/total q,-(energySix q/total q)) ∧
    signedDisplay (address 6 q)=(-(energyTwo q/total q),energySix q/total q) := by
  have ha := display_raw (contrast q) (bound_contrast q)
  have h₁ : (1+contrast q)/2=energyTwo q/total q := by
    unfold contrast
    change (1+(energyTwo q-energySix q)/total q)/2=_
    field_simp [h.ne'];unfold total;ring
  have h₂ : (1-contrast q)/2=energySix q/total q := by
    unfold contrast
    change (1-(energyTwo q-energySix q)/total q)/2=_
    field_simp [h.ne'];unfold total;ring
  have hs : signedDisplay (address 2 q)=(energyTwo q/total q,-(energySix q/total q)) := by
    simpa only [address,h₁,h₂] using ha
  refine ⟨hs,?_⟩
  rw [show address 6 q=address 2 q+4 by unfold address;ring,display_shift,hs,neg_neg]

theorem address_before_iff (b : ℝ) (q : ℂ) : address b q<b ↔ 0<current centeredXi q := by
  have h₁ : 0≤energyTwo q := normSq_nonneg _
  have h₂ : 0≤energySix q := normSq_nonneg _
  have ht : 0≤total q := add_nonneg h₁ h₂
  have hh : current centeredXi q=energyTwo q-energySix q := rfl
  have hp : 0<4/Real.pi := by positivity
  have ha : 0<Real.arctan (contrast q) ↔ 0<contrast q := by
    simpa only [Real.arctan_zero] using (Real.arctan_strictMono.lt_iff_lt (a := 0) (b := contrast q))
  rw [address, sub_lt_self_iff, mul_pos_iff_of_pos_left hp, ha, contrast]
  by_cases h : total q=0
  · have hd : current centeredXi q=0 := by rw [total] at h;rw [hh];linarith
    simp [h,hd]
  · exact div_pos_iff_of_pos_right (lt_of_le_of_ne ht (Ne.symm h))

theorem zero_address (b : ℝ) (p : Zero) : address b p.1 = b := by
  simp [address,contrast_at_zero]

/-- The actual analytic phase address has a derivative at every zero, including
multiple zeros with zero raw energy. The pole address at the zero is its
continuous, centered value. -/
theorem address_derivative (p : Zero) (v : ℂ) (hv : v≠0) (b : ℝ) :
    HasDerivAt (fun h : ℝ => address b (p.1+h*v))
      (-8*v.re/(Real.pi*(multiplicity p:ℝ))) 0 := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  change centeredXi =ᶠ[𝓝 p.1] fun z => (z-p.1)^(multiplicity p)*B z at hf
  have hm := mult_pos p
  have hquot : Tendsto (fun h : ℝ => imbalance (centeredXi (p.1+h*v)) (deriv centeredXi (p.1+h*v)) / h)
        (𝓝[≠] 0) (𝓝 (v.re/(multiplicity p:ℝ))) := by
    cases he : multiplicity p with
    | zero => omega
    | succ n =>
      rw [he] at hf
      simpa only [Nat.cast_succ] using directional_imbalance hB hb hf v hv
  let f (h : ℝ) := contrast (p.1+h*v)
  have hz : f 0=0 := by simp [f,contrast_at_zero]
  have hd : HasDerivAt f (2*(v.re/(multiplicity p:ℝ))) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [slope_fun_def_field,hz,sub_zero]
    have hh := hquot.const_mul 2
    apply hh.congr'
    exact Eventually.of_forall fun t => by dsimp [f];rw [contrast_eq_imbalance];ring
  have haddr := (hd.arctan.const_mul (4/Real.pi)).const_sub b
  change HasDerivAt (fun h : ℝ => b-4/Real.pi*Real.arctan (f h)) _ 0
  convert haddr using 1
  rw [hz]
  ring

def radialSpeed (b : ℝ) (q : ℂ) := deriv (fun h : ℝ => address b (q+h*q)) 0

theorem radial_speed_at_zero (p : Zero) (b : ℝ) :
    radialSpeed b p.1= -8*p.1.re/(Real.pi*(multiplicity p:ℝ)) := by
  have hp : p.1≠0 := by
    intro h
    exact centeredXi_real_ne_zero 0 (by simpa [h] using p.2)
  exact (address_derivative p p.1 hp b).deriv

/-- The complete reflection energy (31a) expressed through the slope of the
actual Price–Edge phase address on the radial trace. No sign hypothesis is used. -/
theorem reflection_energy_from_address (T b : ℝ) :
    energy T = (Real.pi^2/8)*∑ q ∈ representatives T,
      (weight q)^3*q.im^2*(radialSpeed b q)^2 := by
  rw [energy,Wells.equation_31a]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  let p : Zero := ⟨q, ((mem_representatives q T).mp hq).1⟩
  have hW : weight q = (multiplicity p:ℝ) := by rw [weight,dif_pos ((mem_representatives q T).mp hq).1]
  rw [hW,show radialSpeed b q = -8*q.re/(Real.pi*(multiplicity p:ℝ)) from radial_speed_at_zero p b]
  have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
  field_simp [Real.pi_ne_zero,hm] <;> ring

theorem stationary_address_iff_RH (b : ℝ) :
    (∀ p : Zero, radialSpeed b p.1=0) ↔ RiemannHypothesis := by
  rw [←xi_confinement_iff_RH]
  constructor
  · intro H q hq
    let p : Zero := ⟨q,hq⟩
    have h := H p
    rw [radial_speed_at_zero] at h
    have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
    have h0 := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero Real.pi_ne_zero hm)
    change (-8:ℝ)*q.re=0 at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  · intro H p
    rw [radial_speed_at_zero,H p.1 p.2]
    simp

/-- An independent displacement reading from the first nonconstant Pascal–Hasse
row gives the same local radial indicator speed at each true completed zero. -/
theorem radial_speed_from_pascal (p : Zero) (b : ℝ) :
    radialSpeed b p.1 = -2*
      (Real.log (normSq (Wells.RadialReturn.rowSignal (Wells.reflect p.1))) -
       Real.log (normSq (Wells.RadialReturn.rowSignal p.1))) /
      (Real.pi*(multiplicity p:ℝ)*Real.log 2) := by
  rw [radial_speed_at_zero,Wells.RadialReturn.same_height_power,Wells.RadialReturn.row_signal_power,
      Wells.RadialReturn.row_signal_power, Complex.neg_re,
      Real.log_rpow (by norm_num : (0:ℝ)<2), Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have hlog : Real.log 2≠0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
  field_simp [Real.pi_ne_zero,hlog,hm] <;> ring

/-- On both sides of every zero the opposed displays approach their central
addresses from opposite sides. The sampling height is fixed in this test. -/
theorem four_approaches_at_zero (p : Zero) :
    ∀ᶠ h : ℝ in 𝓝 0,
      (0<h → address 2 (p.1+h)<2 ∧ address 6 (p.1+h)<6) ∧
      (h<0 → 2<address 2 (p.1+h) ∧ 6<address 6 (p.1+h)) := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  have hm := mult_pos p
  cases hn : multiplicity p with
  | zero => omega
  | succ n =>
    change centeredXi =ᶠ[𝓝 p.1] fun z => (z-p.1)^(multiplicity p)*B z at hf
    rw [hn] at hf
    filter_upwards [lemma5_sign hB hb hf] with h hh
    constructor
    · intro hp
      exact ⟨(address_before_iff ..).mpr (hh.2 hp),(address_before_iff ..).mpr (hh.2 hp)⟩
    · intro hn
      have hn' := hh.1 hn
      have side (b : ℝ) : b < address b (p.1+h) := by
        apply lt_of_le_of_ne
        · exact le_of_not_gt (fun H => (not_lt_of_ge (le_of_lt hn')) ((address_before_iff ..).mp H))
        · intro H;exact hn'.ne ((at_center ..).mp H.symm)
      exact ⟨side 2,side 6⟩

/-- At every height on the critical line the indicator has a signed zero sum
in both opposed views and total unsigned budget one.  This includes the
continued reading at a multiple zero. -/
theorem signed_readings_at_half (y : ℝ) :
    let q : ℂ := (y:ℂ)*I
    current centeredXi q=0 ∧
    signedDisplay (address 2 q)=(1/2,-1/2) ∧
    signedDisplay (address 6 q)=(-1/2,1/2) := by
  dsimp only
  have hx : ((y:ℂ)*I).re=0 := by simp
  have h₂ := critical_line_at_center 2 ((y:ℂ)*I) hx
  have h₆ := critical_line_at_center 6 ((y:ℂ)*I) hx
  rw [h₂,h₆]
  exact ⟨(at_center ..).mp h₂,signed_balance_positions.2.1,signed_balance_positions.2.2.2⟩

theorem midpoint_iff_half_share (b : ℝ) (q : ℂ) (h : 0<total q) :
    address b q=b ↔ energyTwo q/total q=1/2 := by
  rw [at_center,completed_bisector q h,mul_eq_zero]
  have H : 2*total q ≠ 0 := (mul_pos (by norm_num) h).ne'
  simp [H,sub_eq_zero]

theorem address_band (b : ℝ) (q : ℂ) : b-1 ≤ address b q ∧ address b q ≤ b+1 := by
  obtain ⟨hlo,hhi⟩ := bound_contrast q
  have hl := Real.arctan_mono hlo
  have hu := Real.arctan_mono hhi
  rw [Real.arctan_neg,Real.arctan_one] at hl
  rw [Real.arctan_one] at hu
  have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ)≤4/Real.pi)
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ)≤4/Real.pi)
  have he : 4/Real.pi*(Real.pi/4) = 1 := by field_simp [Real.pi_ne_zero]
  rw [mul_neg,he] at h₁
  rw [he] at h₂
  unfold address
  constructor <;> linarith

/-- Reflect the observed half-strip at fixed height. Exchanging P2 and P6
reflects their two calibrated image addresses about 4. -/
theorem mirrored_addresses (q : ℂ) : address 6 (mirror q)=8-address 2 q := by
  have ht : total (mirror q)=total q := by
    obtain ⟨h₁,h₂⟩ := same_height_routes q
    unfold total energyTwo energySix
    rw [h₁,h₂,normSq_conj,normSq_conj,add_comm]
  have hc : contrast (mirror q) = -contrast q := by rw [contrast,mirror_current,ht,neg_div,contrast]
  rw [address,address,hc,Real.arctan_neg]
  ring

end Wells.CompletedReadout
end

#print axioms Wells.CompletedReadout.contrast_at_zero
#print axioms Wells.CompletedReadout.bound_contrast
#print axioms Wells.CompletedReadout.completed_bisector
#print axioms Wells.CompletedReadout.contrast_eq_imbalance
#print axioms Wells.CompletedReadout.at_center
#print axioms Wells.CompletedReadout.critical_line_at_center
#print axioms Wells.CompletedReadout.indicator_reads_completed
#print axioms Wells.CompletedReadout.address_before_iff
#print axioms Wells.CompletedReadout.zero_address
#print axioms Wells.CompletedReadout.address_derivative
#print axioms Wells.CompletedReadout.radial_speed_at_zero
#print axioms Wells.CompletedReadout.reflection_energy_from_address
#print axioms Wells.CompletedReadout.stationary_address_iff_RH
#print axioms Wells.CompletedReadout.radial_speed_from_pascal
#print axioms Wells.CompletedReadout.four_approaches_at_zero
#print axioms Wells.CompletedReadout.signed_readings_at_half
#print axioms Wells.CompletedReadout.midpoint_iff_half_share
#print axioms Wells.CompletedReadout.address_band
#print axioms Wells.CompletedReadout.mirrored_addresses
