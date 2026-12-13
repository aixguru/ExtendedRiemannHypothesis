module

public import Mathlib
public import Theorem6_HasseTail
public import Theorem6_Spacetime

@[expose] public section

/-! # The two D₄ radial readings at one actual zeta zero

Equations (16) and (20)–(24) of Wells's Essential manuscript define the
Pascal–Hasse rows, completion, and retained infinite tail. Here the two
root readings Y+Z and Y−Z use the same centered complex radial input,
the same clock, and the same completed state at every depth.
-/

open Complex Filter
open scoped Topology BigOperators
open Wells.Current Wells.HeightShift Wells.XiHadamard Wells.FullView
open Wells.SphericalObserver Wells.Spacetime

noncomputable section
namespace Wells.D4ActualZeta

def etaFactor (s : ℂ) : ℂ := 1 - (2 : ℂ) ^ (1 - s)

def completionFactor (s : ℂ) : ℂ := s * (s - 1) * Gammaℝ s / (2 * etaFactor s)

/-- The exact finite rows and the full infinite remainder at depth N. -/
def completedState (N : ℕ) (q : ℂ) : ℂ :=
  let s : ℂ := 1 / 2 + q
  completionFactor s * ((∑ n ∈ Finset.range N, row n s) + Wells.HasseTail.tail N s)

private theorem etaFactor_ne_zero {s : ℂ} (hs : s.re < 1) : etaFactor s ≠ 0 := by
  intro h
  have he : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h).symm
  have hb : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
    simpa only [ofReal_ofNat, sub_re, one_re] using
      (norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s))
  rw [he, norm_one] at hb
  exact (ne_of_gt (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hs))) hb.symm

private theorem gammaR_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  rw [hn] at hs
  simp [mul_re] at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The D₄ head and true tail reconstruct the original completed zeta function. -/
theorem completedState_eq_xi (N : ℕ) (q : ℂ)
    (hl : 0 < ((1 / 2 : ℂ) + q).re) (hr : ((1 / 2 : ℂ) + q).re < 1) :
    completedState N q = centeredXi q := by
  let s : ℂ := 1 / 2 + q
  change 0 < s.re at hl
  change s.re < 1 at hr
  have h0 : s ≠ 0 := by intro h; rw [h, zero_re] at hl; exact (lt_irrefl 0) hl
  have h1 : s ≠ 1 := by intro h; rw [h, one_re] at hr; exact (lt_irrefl 1) hr
  have hh := Wells.HasseTail.hasse_eta hl h1
  have hsum : (∑ n ∈ Finset.range N, row n s) + Wells.HasseTail.tail N s =
      etaFactor s * riemannZeta s :=
    (hh.summable.sum_add_tsum_nat_add N).trans hh.tsum_eq
  change completionFactor s * ((∑ n ∈ Finset.range N, row n s) +
    Wells.HasseTail.tail N s) = xi s
  rw [hsum, xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  unfold completionFactor
  calc
    _ = (s * (s - 1) * completedRiemannZeta s / 2) *
        (Gammaℝ s / Gammaℝ s) * (etaFactor s / etaFactor s) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by simp [etaFactor_ne_zero hr, gammaR_ne_zero hl]

private theorem upper_in_strip (p : Upper) :
    0 < ((1 / 2 : ℂ) + p.1.1).re ∧ ((1 / 2 : ℂ) + p.1.1).re < 1 := by
  have hl := xi_right_bound (-p.1.1) ((xi_even p.1.1).trans p.1.2)
  have hr := xi_right_bound p.1.1 p.1.2
  simp only [neg_re] at hl
  simp only [add_re, div_ofNat_re, one_re]
  constructor <;> linarith

private theorem completedState_local (N : ℕ) (p : Upper) :
    completedState N =ᶠ[𝓝 p.1.1] centeredXi := by
  let reInput (q : ℂ) := ((1 / 2 : ℂ) + q).re
  have hc : Continuous reInput := continuous_re.comp (continuous_const.add continuous_id)
  obtain ⟨hl, hr⟩ := upper_in_strip p
  have ht := hc.continuousAt (x := p.1.1)
  filter_upwards [ht.eventually (eventually_gt_nhds hl), ht.eventually (eventually_lt_nhds hr)]
    with q hqL hqR
  exact completedState_eq_xi N q hqL hqR

/-- The D₄ section containing the plane with coordinates Y and Z. -/
def sectionCoordinates (N : ℕ) (q : ℂ) : Fin 4 → ℝ :=
  let P := stateOf (completedState N q) (deriv (completedState N) q)
  ![P 1, P 0, 0, P 2]

/-- For sign ±1 the reading on one of the two signed roots e₁ ± e₄
in the section's four-coordinate indexing. -/
def rootReading (N : ℕ) (sign : ℝ) (q : ℂ) : ℝ :=
  sectionCoordinates N q 0 + sign * sectionCoordinates N q 3

private theorem rootReading_local (N : ℕ) (sign : ℝ) (p : Upper) :
    rootReading N sign =ᶠ[𝓝 p.1.1] fun q => observe (vec 0 1 sign) (state q) := by
  have hf := completedState_local N p
  filter_upwards [hf, hf.deriv] with q hval hder
  unfold rootReading sectionCoordinates
  rw [hval, hder]
  simp [state, observe, vec, PiLp.inner_apply, Fin.sum_univ_succ,
    EuclideanSpace.equiv, real_inner_comm, mul_comm]

def centeredRay (ρ : ℂ) (t : ℝ) : ℂ :=
  let p : ℂ := ρ - 1 / 2
  p + (t : ℂ) * (p / (‖p‖ : ℂ))

/-- Both readings are evaluated at the very same radial input for each t. -/
def readings (N : ℕ) (ρ : ℂ) (t : ℝ) : ℝ × ℝ :=
  (rootReading N 1 (centeredRay ρ t), rootReading N (-1) (centeredRay ρ t))

def rates (N : ℕ) (ρ : ℂ) : ℝ × ℝ := deriv (readings N ρ) 0

/-- The normalized phase-2 and phase-6 shares from the same D₄ state. -/
def phaseShares (N : ℕ) (ρ : ℂ) (t : ℝ) : ℝ × ℝ :=
  let z := sectionCoordinates N (centeredRay ρ t) 3
  ((1 + z) / 2, (1 - z) / 2)

def completedMultiplicity (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) : ℕ :=
  multiplicity (upperOfZetaZero ρ hz hy).1

private theorem centered_radius_pos (ρ : ℂ) (hy : 0 < ρ.im) : 0 < ‖ρ - 1 / 2‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have hi := congrArg Complex.im hz
  simp at hi
  exact (ne_of_gt hy) hi

theorem unit_radial_direction (ρ : ℂ) (hy : 0 < ρ.im) :
    ‖(ρ - 1 / 2) / (‖ρ - 1 / 2‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (centered_radius_pos ρ hy)]
  exact div_self (centered_radius_pos ρ hy).ne'

theorem values_at_same_zeta_zero (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    readings N ρ 0 = (0, 0) ∧ phaseShares N ρ 0 = (1 / 2, 1 / 2) := by
  let p := upperOfZetaZero ρ hz hy
  have hf := completedState_local N p
  have hq : centeredRay ρ 0 = p.1.1 := by simp [centeredRay, p, upperOfZetaZero]
  have hstate : sectionCoordinates N (centeredRay ρ 0) = ![0, -1, 0, 0] := by
    rw [hq]
    unfold sectionCoordinates
    rw [hf.self_of_nhds, hf.deriv.self_of_nhds]
    change ![state p.1.1 1, state p.1.1 0, 0, state p.1.1 2] = _
    rw [state_at_zero p.1]
    simp [vec, EuclideanSpace.equiv]
  simp [readings, rootReading, phaseShares, hstate]

private theorem root_derivative_at_zeta_zero (N : ℕ) (sign : ℝ)
    (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    HasDerivAt (fun t : ℝ => rootReading N sign (centeredRay ρ t))
      (2 * (ρ.im + sign * (ρ.re - 1 / 2)) /
        ((completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖)) 0 := by
  let p := upperOfZetaZero ρ hz hy
  let v : ℂ := p.1.1 / (‖p.1.1‖ : ℂ)
  have h := projected_velocity p.1 v 0 1 sign
  have hp : p.1.1 = ρ - 1 / 2 := rfl
  have hpath : Tendsto (centeredRay ρ) (𝓝 0) (𝓝 p.1.1) := by
    have hc : Continuous (centeredRay ρ) := by unfold centeredRay; fun_prop
    simpa [centeredRay, hp] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have heq := (rootReading_local N sign p).comp_tendsto hpath
  have hd := h.congr_of_eventuallyEq heq
  change HasDerivAt (fun t : ℝ => rootReading N sign (centeredRay ρ t)) _ 0 at hd
  convert hd using 1
  have hx : p.1.1.re = ρ.re - 1 / 2 := by simp [hp, sub_re]
  have hy' : p.1.1.im = ρ.im := by simp [hp]
  have hm : (multiplicity p.1 : ℝ) = completedMultiplicity ρ hz hy := rfl
  try dsimp only [v]
  rw [div_ofReal_im, div_ofReal_re, hx, hy', hm, hp]
  ring

/-- The paired derivative at one actual zeta zero with an arbitrary positive height. -/
theorem both_rates_at_same_zeta_zero (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    HasDerivAt (readings N ρ)
      (2 * (ρ.im + (ρ.re - 1 / 2)) / ((completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖),
       2 * (ρ.im - (ρ.re - 1 / 2)) / ((completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖)) 0 := by
  have h := (root_derivative_at_zeta_zero N 1 ρ hz hy).prodMk
      (root_derivative_at_zeta_zero N (-1) ρ hz hy)
  change HasDerivAt (readings N ρ) _ 0 at h
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using h

theorem both_phase_share_rates_at_same_zero (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    let a := (ρ.re - 1 / 2) / ((completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖)
    HasDerivAt (phaseShares N ρ) (a, -a) 0 := by
  let x := ρ.re - 1 / 2
  let den := (completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖
  let z (t : ℝ) := sectionCoordinates N (centeredRay ρ t) 3
  have hd : HasDerivAt z (2 * x / den) 0 := by
    have hp := root_derivative_at_zeta_zero N 1 ρ hz hy
    have hm := root_derivative_at_zeta_zero N (-1) ρ hz hy
    convert (hp.sub hm).div_const 2 using 1
    · funext t
      simp only [z, rootReading, Pi.sub_apply]
      ring
    · dsimp only [x, den]
      ring
  have h₂ := (hd.const_add 1).div_const 2
  have h₆ := (hd.neg.const_add 1).div_const 2
  have hscale : (2 * x / den) / 2 = x / den := by ring
  have hneg : -(2 * x / den) / 2 = -(x / den) := by ring
  change HasDerivAt (fun t => ((1 + z t) / 2, (1 - z t) / 2)) (x / den, -(x / den)) 0
  have hpair := h₂.prodMk h₆
  rw [hscale, hneg] at hpair
  change HasDerivAt (fun t => ((1 + z t) / 2, (1 + -z t) / 2)) _ 0 at hpair
  simpa only [sub_eq_add_neg] using hpair

theorem rates_independent_of_depth (N M : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    rates N ρ = rates M ρ := by
  rw [rates, (both_rates_at_same_zeta_zero N ρ hz hy).deriv,
    rates, (both_rates_at_same_zeta_zero M ρ hz hy).deriv]

theorem rate_difference (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    (rates N ρ).1 - (rates N ρ).2 =
      4 * (ρ.re - 1 / 2) / ((completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖) := by
  rw [rates, (both_rates_at_same_zeta_zero N ρ hz hy).deriv]
  dsimp
  ring

theorem same_zero_rates_equal_iff (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    (rates N ρ).1 = (rates N ρ).2 ↔ ρ.re = 1 / 2 := by
  have hm : (completedMultiplicity ρ hz hy : ℝ) ≠ 0 := by
    exact_mod_cast (mult_pos (upperOfZetaZero ρ hz hy).1).ne'
  have hden : (completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖ ≠ 0 :=
    mul_ne_zero hm (centered_radius_pos ρ hy).ne'
  rw [← sub_eq_zero, rate_difference N ρ hz hy]
  simp only [div_eq_zero_iff, hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]

theorem both_rates_on_critical_line (N : ℕ) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im)
    (hline : ρ.re = 1 / 2) :
    rates N ρ = (2 / (completedMultiplicity ρ hz hy : ℝ),
                 2 / (completedMultiplicity ρ hz hy : ℝ)) := by
  have hre : (ρ - 1 / 2).re = 0 := by simp [sub_re, hline]
  have him : (ρ - 1 / 2).im = ρ.im := by simp
  have hr : ‖ρ - 1 / 2‖ = ρ.im := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, zero_mul, zero_add]
    simpa only [pow_two, abs_of_pos hy] using Real.sqrt_sq_eq_abs (ρ.im)
  rw [rates, (both_rates_at_same_zeta_zero N ρ hz hy).deriv, hline, sub_self, add_zero, sub_zero, hr]
  rw [mul_div_mul_right _ _ hy.ne']

/-- The universal same-input equality is precisely Mathlib's Riemann hypothesis. -/
theorem all_same_zero_rates_equal_iff_RH (N : ℕ) :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → (rates N ρ).1 = (rates N ρ).2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply upper_confinement_iff_RH.mp
    intro p
    let ρ : ℂ := 1 / 2 + p.1.1
    obtain ⟨hl, hr⟩ := upper_in_strip p
    have h0 : ρ ≠ 0 := by intro hz; change 0 < ρ.re at hl; simp [hz] at hl
    have h1 : ρ ≠ 1 := by intro hz; change ρ.re < 1 at hr; simp [hz] at hr
    have hx : xi ρ = 0 := p.1.2
    rw [xi_eq_completed h0 h1] at hx
    have hcomp : completedRiemannZeta ρ = 0 := by simpa [h0, sub_ne_zero.mpr h1] using hx
    have hz : riemannZeta ρ = 0 := by rw [riemannZeta_def_of_ne_zero h0, hcomp, zero_div]
    have hy : 0 < ρ.im := by simpa [ρ] using p.2
    have hre := (same_zero_rates_equal_iff N ρ hz hy).mp (h ρ hz hy)
    simp only [ρ, add_re, div_ofNat_re, one_re] at hre
    linarith
  · intro h ρ hz hy
    have h0 := upper_confinement_iff_RH.mpr h (upperOfZetaZero ρ hz hy)
    apply (same_zero_rates_equal_iff N ρ hz hy).mpr
    simpa [upperOfZetaZero, sub_re, sub_eq_zero] using h0

end Wells.D4ActualZeta
end

#print axioms Wells.D4ActualZeta.completedState_eq_xi
#print axioms Wells.D4ActualZeta.unit_radial_direction
#print axioms Wells.D4ActualZeta.values_at_same_zeta_zero
#print axioms Wells.D4ActualZeta.both_rates_at_same_zeta_zero
#print axioms Wells.D4ActualZeta.both_phase_share_rates_at_same_zero
#print axioms Wells.D4ActualZeta.rates_independent_of_depth
#print axioms Wells.D4ActualZeta.rate_difference
#print axioms Wells.D4ActualZeta.same_zero_rates_equal_iff
#print axioms Wells.D4ActualZeta.both_rates_on_critical_line
#print axioms Wells.D4ActualZeta.all_same_zero_rates_equal_iff_RH
