module

public import Mathlib
public import Theorem6_EveryCrossing

@[expose] public section

/-! # Time, distance and phase contrast at zeros of positive height

The spatial coordinates are those of the completed phase observer. A clock
records the real parameter of the curve. Angular speed, speed along a vertical
input, and the signed radial rate of the phase contrast are measured separately.
The radius is one and the angular coordinate is in radians.
-/

open Complex Filter
open scoped Topology ComplexConjugate
open Wells.Current Wells.XiHadamard Wells.SphericalObserver Wells.FullView
open Wells.Meridian Wells.MeridianCrossing Wells.CompletedReadout

noncomputable section
namespace Wells.Spacetime

/-- Time together with the two displayed coordinates and the sweep coordinate. -/
abbrev Event := ℝ × ((ℝ × ℝ) × ℝ)

def event (t : ℝ) (P : Space) : Event := (t, (xy P, P 2))

def observer (d : ℝ) (angle : ℝ → ℝ) (t : ℝ) : Event :=
  (t, ((-Real.cos (angle t), 0), d * Real.sin (angle t)))

def tangent (d a ω : ℝ) : Event :=
  (1, ((Real.sin a * ω, 0), d * Real.cos a * ω))

/-- Euclidean speed of the spatial part; the time coordinate is the parameter. -/
def spatialSpeed (v : Event) : ℝ :=
  Real.sqrt (v.2.1.1 ^ 2 + v.2.1.2 ^ 2 + v.2.2 ^ 2)

theorem observer_derivative {angle : ℝ → ℝ} {t ω : ℝ}
    (d : ℝ) (h : HasDerivAt angle ω t) :
    HasDerivAt (observer d angle) (tangent d (angle t) ω) t := by
  have hx : HasDerivAt (fun s => -Real.cos (angle s)) (Real.sin (angle t) * ω) t := by
    have hcos := ((Real.hasDerivAt_cos (angle t)).comp t h).neg
    change HasDerivAt (fun s => -Real.cos (angle s)) _ t at hcos
    simpa using hcos
  have hz : HasDerivAt (fun s => d * Real.sin (angle s)) (d * Real.cos (angle t) * ω) t := by
    simpa [mul_assoc] using (((Real.hasDerivAt_sin (angle t)).comp t h).const_mul d)
  exact (hasDerivAt_id t).prodMk ((hx.prodMk (hasDerivAt_const t (0 : ℝ))).prodMk hz)

private theorem tangent_speed {d : ℝ} (hd : d = 1 ∨ d = -1) (a ω : ℝ) :
    spatialSpeed (tangent d a ω) = |ω| := by
  have hsq : (Real.sin a * ω)^2 + (0 : ℝ)^2 + (d * Real.cos a * ω)^2 = ω^2 := by
    rcases hd with rfl | rfl <;> simp [mul_pow, ← add_mul, Real.sin_sq_add_cos_sq]
  exact (congrArg Real.sqrt hsq).trans (Real.sqrt_sq_eq_abs ω)

/-- At every differentiable clock time, the speed around the unit sphere is the
absolute angular rate. This permits a nonconstant rate and either orientation. -/
theorem sweep_speed_at_time {d t ω : ℝ} {angle : ℝ → ℝ} (hd : d = 1 ∨ d = -1)
    (h : HasDerivAt angle ω t) : spatialSpeed (deriv (observer d angle) t) = |ω| := by
  rw [(observer_derivative d h).deriv, tangent_speed hd]

theorem unit_sweep_speed (τ : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1) (t : ℝ) :
    spatialSpeed (deriv (observer d (fun s => s - τ)) t) = 1 := by
  simpa using sweep_speed_at_time hd ((hasDerivAt_id t).sub_const τ)

/-- Total distance travelled is the integral of speed, even over repeated turns. -/
theorem unit_sweep_distance (τ : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, spatialSpeed (deriv (observer d (fun s => s - τ)) t)) = |b - a| := by
  simp [unit_sweep_speed τ hd, abs_of_nonneg (sub_nonneg.mpr hab)]

private theorem event_arc {d : ℝ} (hd : d = 1 ∨ d = -1) (τ t : ℝ) :
    event t (arc (d * (t - τ))) = observer d (fun s => s - τ) t := by
  change (t, ((-Real.cos (d * (t - τ)), (0 : ℝ)), Real.sin (d * (t - τ)))) = _
  rcases hd with rfl | rfl
  · simp [observer]
  · simp only [observer, neg_one_mul, Real.cos_neg, Real.sin_neg]

/-- A local input through the actual zero, synchronized to the chosen time.
This records balances at the event, both projected velocities and the full local
trace; speed is recovered from the derivative of that trace. -/
def TimedCrossingAt (p : Upper) (τ d : ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, γ τ = p.1.1 ∧ ContinuousAt γ τ ∧ contrast (γ τ) = 0 ∧
    phaseShares (γ τ) = (1/2, 1/2) ∧
    (∀ᶠ t in 𝓝 τ, event t (state (γ t)) = observer d (fun s => s - τ) t) ∧
    HasDerivAt (fun t => event t (state (γ t))) (1, ((0, 0), d)) τ ∧
    (∀ᶠ t in 𝓝 τ, spatialSpeed (deriv (fun s => event s (state (γ s))) t) = 1)

/-- Every genuine positive-height centered xi zero admits such a timed crossing
locally, in either direction, with speed one throughout that neighborhood. -/
theorem timed_crossing_at_every_upper_zero (p : Upper) (τ : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    TimedCrossingAt p τ d := by
  obtain ⟨q, hq, hcont, hstate, _, _, _⟩ := Wells.EveryCrossing.local_crossing_at_every_xi_zero p.1 hd
  let γ := fun t : ℝ => q (t - τ)
  have hclock : Tendsto (fun t : ℝ => t - τ) (𝓝 τ) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t - τ) := by fun_prop
    simpa only [sub_self] using h.tendsto τ
  have hval : γ τ = p.1.1 := by simpa [γ] using hq
  have heq : (fun t => event t (state (γ t))) =ᶠ[𝓝 τ] observer d (fun s => s - τ) :=
    (hclock.eventually hstate).mono fun t ht => (congrArg (event t) ht).trans (event_arc hd τ t)
  have hdτ := (observer_derivative d ((hasDerivAt_id τ).sub_const τ)).congr_of_eventuallyEq heq
  refine ⟨γ, hval, ?_, hval ▸ contrast_at_zero p.1, ?_, heq, ?_, ?_⟩
  · simpa [ContinuousAt, γ, Function.comp_def] using hcont.tendsto.comp hclock
  · rw [hval, shares_from_z, z_is_contribution, contrast_at_zero]
    norm_num
  · simpa [tangent] using hdτ
  · exact heq.deriv.mono fun t ht => (congrArg spatialSpeed ht).trans (unit_sweep_speed τ hd t)

/-- With time equal to a shift of the imaginary coordinate, both the zero
longitudinal rate and the strictly positive spatial speed hold at every zero. -/
theorem vertical_time_motion (p : Upper) :
    HasDerivAt (fun t : ℝ => contrast (p.1.1 + t * I)) 0 0 ∧
    ‖deriv (fun t : ℝ => state (p.1.1 + t * I)) 0‖ = 2 / (multiplicity p.1 : ℝ) ∧
    0 < 2 / (multiplicity p.1 : ℝ) := by
  have h := projected_velocity p.1 I 0 0 1
  have axis (P : Space) : observe (vec 0 0 1) P = P 2 := by
    simp [observe, vec, PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.equiv, real_inner_comm]
  simp_rw [axis, z_is_contribution] at h
  have hm : 0 < (multiplicity p.1 : ℝ) := by exact_mod_cast mult_pos p.1
  have hs : 0 < 2 / (multiplicity p.1 : ℝ) := by positivity
  refine ⟨by simpa using h, ?_, hs⟩
  rw [(full_velocity p.1 I).deriv]
  have hsquare : ‖velocity p.1 I‖ ^ 2 = (2 / (multiplicity p.1 : ℝ)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, velocity, Wells.FullView.dot_vec]
    simp [pow_two]
  nlinarith [norm_nonneg (velocity p.1 I)]

/-- Original complex input moved along its radius by a differentiable clock. -/
def radialContrast (p : Upper) (clock : ℝ → ℝ) (t : ℝ) : ℝ :=
  contrast (p.1.1 + (clock t : ℂ) * p.1.1)

theorem timed_radial_velocity (p : Upper) {clock : ℝ → ℝ} {τ v : ℝ}
    (h0 : clock τ = 0) (hv : HasDerivAt clock v τ) :
    HasDerivAt (radialContrast p clock) ((2 * p.1.1.re / (multiplicity p.1 : ℝ)) * v) τ := by
  exact (radial_contrast_speed p.1).comp_of_eq τ hv h0.symm

theorem regular_radial_rest_iff (p : Upper) {clock : ℝ → ℝ} {τ v : ℝ}
    (h0 : clock τ = 0) (hv : HasDerivAt clock v τ) (hmoving : v ≠ 0) :
    deriv (radialContrast p clock) τ = 0 ↔ p.1.1.re = 0 := by
  rw [(timed_radial_velocity p h0 hv).deriv]
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  simp [hmoving, hm]

/-- Use the actual input height as the time on the original ray. -/
def heightClock (p : Upper) (t : ℝ) : ℝ := (t - p.1.1.im) / p.1.1.im

theorem radial_input_height_is_time (p : Upper) (t : ℝ) :
    (p.1.1 + (heightClock p t : ℂ) * p.1.1).im = t := by
  simp [heightClock, p.2.ne']

theorem height_radial_rate (p : Upper) :
    deriv (radialContrast p (heightClock p)) p.1.1.im =
      2 * p.1.1.re / ((multiplicity p.1 : ℝ) * p.1.1.im) := by
  have h := timed_radial_velocity p (show heightClock p p.1.1.im = 0 by simp [heightClock])
      (((hasDerivAt_id p.1.1.im).sub_const p.1.1.im).div_const p.1.1.im)
  rw [h.deriv]
  ring

theorem height_radial_rate_iff_reflection (p : Upper) :
    deriv (radialContrast p (heightClock p)) p.1.1.im = 0 ↔ (p.1.1^2).im = 0 := by
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  rw [height_radial_rate, Wells.square_imaginary_part]
  simp [p.2.ne', hm]

/-- A positive-height zero of Mathlib's zeta gives its actual centered xi zero,
without supplying a real-part hypothesis. -/
theorem centered_of_positive_zeta_zero (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    centeredXi (ρ - 1/2) = 0 := by
  have h0 : ρ ≠ 0 := by rintro rfl; simp at hy
  have h1 : ρ ≠ 1 := by rintro rfl; simp at hy
  have hg : Gammaℝ ρ ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    rw [hn] at hy
    simp at hy
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hc := (div_eq_zero_iff.mp hz).resolve_right hg
  rw [centeredXi, show (1/2 : ℂ) + (ρ-1/2) = ρ by ring, xi_eq_completed h0 h1, hc]
  ring

def upperOfZetaZero (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) : Upper :=
  ⟨⟨ρ - 1/2, centered_of_positive_zeta_zero ρ hz hy⟩, by simpa using hy⟩

/-- Positive heights suffice for critical-line confinement by the even symmetry
of centered xi and the absence of real centered zeros. -/
theorem upper_confinement_iff_RH :
    (∀ p : Upper, p.1.1.re = 0) ↔ RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  constructor
  · intro h z hz
    rcases lt_trichotomy z.im 0 with hn | he | hp
    · have hr : (-z).re = 0 :=
        h ⟨⟨-z, (xi_even z).trans hz⟩, by simpa using neg_pos.mpr hn⟩
      simpa using hr
    · have hr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using he)
      exact (Wells.XiReflection.centeredXi_real_ne_zero z.re (hr ▸ hz)).elim
    · exact h ⟨⟨z, hz⟩, hp⟩
  · intro h p
    exact h _ p.1.2

theorem height_radial_rest_at_every_upper_zero_iff_RH :
    (∀ p : Upper, deriv (radialContrast p (heightClock p)) p.1.1.im = 0) ↔ RiemannHypothesis := by
  apply Iff.trans _ upper_confinement_iff_RH
  apply forall_congr'
  intro p
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  rw [height_radial_rate]
  simp [p.2.ne', hm]

/-- Speed of the completed state per unit increase of input height, on the
vertical line through the zero. Time zero here is elapsed time from the zero. -/
def verticalSpeed (p : Upper) : ℝ :=
  ‖deriv (fun t : ℝ => state (p.1.1 + t * I)) 0‖

/-- Speed per unit change of that same input height, on the ray from the
centered origin through the zero. Time at the event is its actual ordinate. -/
def radialSpeed (p : Upper) : ℝ :=
  ‖deriv (fun t : ℝ => state (p.1.1 + (heightClock p t : ℂ) * p.1.1)) p.1.1.im‖

/-- The difference of the squared speeds measures squared horizontal offset.
Both speeds use the same height scale and the same genuine analytic state. -/
theorem equal_height_speed_identity (p : Upper) :
    radialSpeed p ^ 2 = verticalSpeed p ^ 2 +
      (2 * p.1.1.re / ((multiplicity p.1 : ℝ) * p.1.1.im)) ^ 2 := by
  have h0 : heightClock p p.1.1.im = 0 := by simp [heightClock]
  have hclock : HasDerivAt (heightClock p) (1 / p.1.1.im) p.1.1.im :=
    ((hasDerivAt_id p.1.1.im).sub_const p.1.1.im).div_const p.1.1.im
  have hd := (full_velocity p.1 p.1.1).scomp_of_eq p.1.1.im hclock h0.symm
  change HasDerivAt (fun t : ℝ => state (p.1.1 + (heightClock p t : ℂ) * p.1.1))
    ((1 / p.1.1.im) • velocity p.1 p.1.1) p.1.1.im at hd
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  have hy := p.2
  rw [radialSpeed, hd.deriv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hy), mul_pow, radial_speed_sq, Complex.normSq_apply,
    verticalSpeed, (vertical_time_motion p).2.1]
  field_simp [hm, hy.ne'] <;> ring

/-- The two speeds, recorded in height units at the same zero, recover the
magnitude of the original centered horizontal displacement. -/
theorem horizontal_offset_from_speeds (p : Upper) :
    |p.1.1.re| = p.1.1.im / verticalSpeed p *
      Real.sqrt (radialSpeed p ^ 2 - verticalSpeed p ^ 2) := by
  have hm : 0 < (multiplicity p.1 : ℝ) := by exact_mod_cast mult_pos p.1
  have hp := mul_pos hm p.2
  have hs := equal_height_speed_identity p
  have hd : radialSpeed p ^ 2 - verticalSpeed p ^ 2 =
      (2 * p.1.1.re / ((multiplicity p.1 : ℝ) * p.1.1.im)) ^ 2 := by linarith
  rw [hd, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hp, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), verticalSpeed, (vertical_time_motion p).2.1]
  field_simp [hm.ne', p.2.ne'] <;> ring

theorem speeds_agree_iff_centered (p : Upper) :
    radialSpeed p = verticalSpeed p ↔ p.1.1.re = 0 := by
  have hs := equal_height_speed_identity p
  have hm : (multiplicity p.1 : ℝ) ≠ 0 := by exact_mod_cast (mult_pos p.1).ne'
  have hz : 2 * p.1.1.re / ((multiplicity p.1 : ℝ) * p.1.1.im) = 0 ↔ p.1.1.re = 0 := by
    simp [p.2.ne', hm]
  constructor
  · intro h
    rw [h] at hs
    apply hz.mp
    nlinarith [sq_nonneg (2 * p.1.1.re / ((multiplicity p.1 : ℝ) * p.1.1.im))]
  · intro hx
    rw [hz.mpr hx] at hs
    have hr : 0 ≤ radialSpeed p := norm_nonneg _
    have hv : 0 ≤ verticalSpeed p := norm_nonneg _
    nlinarith

theorem equal_height_speeds_at_every_upper_zero_iff_RH :
    (∀ p : Upper, radialSpeed p = verticalSpeed p) ↔ RiemannHypothesis :=
  (forall_congr' speeds_agree_iff_centered).trans upper_confinement_iff_RH

/-- Pointwise statement quantified directly over the original Riemann zeta
function, with the only input conditions being a zero and a positive height. -/
theorem motion_at_every_positive_zeta_zero (ρ : ℂ) (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im)
    {d : ℝ} (hd : d = 1 ∨ d = -1) :
    TimedCrossingAt (upperOfZetaZero ρ hz hy) ρ.im d ∧
    (radialSpeed (upperOfZetaZero ρ hz hy) = verticalSpeed (upperOfZetaZero ρ hz hy) ↔
      ρ.re = 1/2) := by
  refine ⟨timed_crossing_at_every_upper_zero _ _ hd, (speeds_agree_iff_centered _).trans ?_⟩
  change (ρ - 1/2).re = 0 ↔ _
  simp [Complex.sub_re, sub_eq_zero]

/-- Making the local clock read the actual positive height at every event.
The implication from all those crossings to confinement is equivalent to RH. -/
theorem confinement_from_height_timed_crossings_iff_RH :
    ((∀ (p : Upper) (d : ℝ), (d = 1 ∨ d = -1) → TimedCrossingAt p p.1.1.im d) →
      ∀ p : Upper, p.1.1.re = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact upper_confinement_iff_RH.mp (h (fun p _ hd => timed_crossing_at_every_upper_zero p _ hd))
  · intro h _
    exact upper_confinement_iff_RH.mpr h

/-- The eight square-dial actions have angles kπ/2 + sθ, for four choices
of k and either sign s. They preserve the spatial speed of a timed sweep. -/
theorem four_views_both_directions {angle : ℝ → ℝ} {t ω d s : ℝ}
    (h : HasDerivAt angle ω t) (hd : d = 1 ∨ d = -1) (k : Fin 4) (hs : s = 1 ∨ s = -1) :
    spatialSpeed (deriv (observer d (fun a => (k.val : ℝ) * (Real.pi / 2) + s * angle a)) t) =
      spatialSpeed (deriv (observer d angle) t) := by
  have ha := (h.const_mul s).const_add ((k.val : ℝ) * (Real.pi / 2))
  rw [sweep_speed_at_time hd ha, sweep_speed_at_time hd h]
  rcases hs with rfl | rfl <;> simp

/-- Spatial speed with input velocity u in the centered complex plane. -/
def directionSpeed (p : Upper) (u : ℂ) : ℝ :=
  ‖deriv (fun t : ℝ => state (p.1.1 + (t : ℂ) * u)) 0‖

/-- At a genuine zero all input directions have the same speed scale, 2/m. -/
theorem speed_for_any_input_direction (p : Upper) (u : ℂ) :
    directionSpeed p u = (2 / (multiplicity p.1 : ℝ)) * ‖u‖ := by
  rw [directionSpeed, (full_velocity p.1 u).deriv]
  have hm : 0 < (multiplicity p.1 : ℝ) := by exact_mod_cast mult_pos p.1
  have hn : 0 ≤ (2 / (multiplicity p.1 : ℝ)) * ‖u‖ := by positivity
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [← real_inner_self_eq_norm_sq, velocity, Wells.FullView.dot_vec, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Both paths travel one unit of actual input distance per unit time. Their
spatial speeds agree at every upper zero, with no restriction on its offset. -/
theorem same_distance_clock_radial_vertical (p : Upper) :
    directionSpeed p (p.1.1 / (‖p.1.1‖ : ℂ)) = verticalSpeed p ∧
      verticalSpeed p = 2 / (multiplicity p.1 : ℝ) := by
  have hp : p.1.1 ≠ 0 := by
    intro hh
    have h := p.2
    simp [hh] at h
  have hnorm : ‖p.1.1 / (‖p.1.1‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hp)]
  have hv := (vertical_time_motion p).2.1
  exact ⟨by rw [speed_for_any_input_direction, hnorm, mul_one]; exact hv.symm, hv⟩

/-- For the unit radial input the signed phase component still resolves its
direction. It is the speed scale times the horizontal component of the unit ray. -/
theorem unit_radial_contrast_rate (p : Upper) :
    HasDerivAt (fun t : ℝ => contrast (p.1.1 + (t : ℂ) * (p.1.1 / (‖p.1.1‖ : ℂ))))
      ((2 / (multiplicity p.1 : ℝ)) * (p.1.1.re / ‖p.1.1‖)) 0 := by
  have h := projected_velocity p.1 (p.1.1 / (‖p.1.1‖ : ℂ)) 0 0 1
  have axis (P : Space) : observe (vec 0 0 1) P = P 2 := by
    simp [observe, vec, PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.equiv, real_inner_comm]
  simp_rw [axis, z_is_contribution] at h
  convert h using 1
  simp [div_ofReal_re]
  ring

/-- The same-height critical-line reflection applied to an actual upper zero. -/
def mirrorUpper (p : Upper) : Upper :=
  ⟨⟨Wells.reflect p.1.1, by
    simp [Wells.reflect, xi_even, Wells.XiReflection.centeredXi_conj, p.1.2]⟩,
    by simpa [Wells.reflect] using p.2⟩

/-- This reflection exchanges the two completed route energies at every input. -/
theorem mirror_exchanges_energies (q : ℂ) :
    energyTwo (Wells.reflect q) = energySix q ∧ energySix (Wells.reflect q) = energyTwo q := by
  have hr := Wells.PhaseHalfTurn.half_turn_swaps_routes (conj q)
  have h2 := congrArg Prod.fst hr
  have h6 := congrArg Prod.snd hr
  dsimp only at h2 h6
  simp only [energyTwo, energySix, Wells.reflect, h2, h6, Wells.XiReflection.centeredXi_conj,
    Wells.RadialReturn.derivative_conjugate, ← map_sub, ← map_add, normSq_conj, and_self]

theorem mirror_reverses_contrast (q : ℂ) : contrast (Wells.reflect q) = -contrast q := by
  obtain ⟨h2, h6⟩ := mirror_exchanges_energies q
  change (energyTwo _ - energySix _) / (energyTwo _ + energySix _) =
    -((energyTwo _ - energySix _) / (energyTwo _ + energySix _))
  rw [h2, h6, add_comm (energySix q), ← neg_div, neg_sub]

/-- On one height clock each path is carried to its own reflected path. -/
theorem mirror_carries_each_path (p : Upper) (t : ℝ) :
    Wells.reflect (p.1.1 + (t : ℂ) * I) = (mirrorUpper p).1.1 + (t : ℂ) * I ∧
    Wells.reflect (p.1.1 + (heightClock p t : ℂ) * p.1.1) =
      (mirrorUpper p).1.1 + (heightClock (mirrorUpper p) t : ℂ) * (mirrorUpper p).1.1 := by
  simp [mirrorUpper, Wells.reflect, heightClock, mul_neg, add_comm]

private theorem horizontal_contrast_slope (p : Upper) :
    HasDerivAt (fun t : ℝ => contrast (p.1.1 + (t : ℂ))) (verticalSpeed p) 0 := by
  have h := projected_velocity p.1 1 0 0 1
  have axis (P : Space) : observe (vec 0 0 1) P = P 2 := by
    simp [observe, vec, PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.equiv, real_inner_comm]
  simp_rw [axis, z_is_contribution] at h
  rw [verticalSpeed, (vertical_time_motion p).2.1]
  simpa using h

theorem mirror_vertical_speed (p : Upper) : verticalSpeed (mirrorUpper p) = verticalSpeed p := by
  have heq (t : ℝ) : contrast ((mirrorUpper p).1.1 + (t : ℂ)) =
      -contrast (p.1.1 + ((-t : ℝ) : ℂ)) := by
    rw [← mirror_reverses_contrast]
    congr 1
    simp [mirrorUpper, Wells.reflect, add_comm]
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hd : HasDerivAt (fun t : ℝ => -contrast (p.1.1 + ((-t : ℝ) : ℂ))) (verticalSpeed p) 0 := by
    have h := ((horizontal_contrast_slope p).comp_of_eq 0 hneg (by simp)).neg
    change HasDerivAt (fun t : ℝ => -contrast (p.1.1 + ((-t : ℝ) : ℂ))) _ 0 at h
    simpa using h
  have hh := horizontal_contrast_slope (mirrorUpper p)
  simp_rw [heq] at hh
  exact hh.unique hd

/-- The full reflected radial contrast function changes sign on the same clock. -/
theorem mirrored_radial_trace (p : Upper) (t : ℝ) :
    radialContrast (mirrorUpper p) (heightClock (mirrorUpper p)) t =
      -radialContrast p (heightClock p) t := by
  unfold radialContrast
  rw [← (mirror_carries_each_path p t).2, mirror_reverses_contrast]

theorem mirror_signed_radial_rate (p : Upper) :
    deriv (radialContrast (mirrorUpper p) (heightClock (mirrorUpper p))) (mirrorUpper p).1.1.im =
      -deriv (radialContrast p (heightClock p)) p.1.1.im := by
  have hf := funext (mirrored_radial_trace p)
  rw [hf]
  simp [mirrorUpper, Wells.reflect]

/-- Opposite signed radial rates have the same square. The vertical and the
radial spatial speeds are each independently preserved by reflection. -/
theorem mirror_radial_speed (p : Upper) : radialSpeed (mirrorUpper p) = radialSpeed p := by
  have he (r : Upper) : radialSpeed r ^ 2 = verticalSpeed r ^ 2 +
      (deriv (radialContrast r (heightClock r)) r.1.1.im)^2 := by
    rw [height_radial_rate, equal_height_speed_identity r]
  have hs := he (mirrorUpper p)
  rw [mirror_vertical_speed, mirror_signed_radial_rate, neg_sq, ← he p] at hs
  have h₁ : 0 ≤ radialSpeed (mirrorUpper p) := norm_nonneg _
  have h₂ : 0 ≤ radialSpeed p := norm_nonneg _
  nlinarith

/-- Reflection pairs the two measurements at the mirrored zero. The
radial/vertical equality at one zero detects whether the input itself is fixed. -/
theorem symmetry_speed_comparison (p : Upper) :
    radialSpeed (mirrorUpper p) = radialSpeed p ∧ verticalSpeed (mirrorUpper p) = verticalSpeed p ∧
    (radialSpeed p = verticalSpeed p ↔ Wells.reflect p.1.1 = p.1.1) :=
  ⟨mirror_radial_speed p, mirror_vertical_speed p,
    (speeds_agree_iff_centered p).trans (Wells.reflection_fixed_iff _).symm⟩

end Wells.Spacetime
end

#print axioms Wells.Spacetime.sweep_speed_at_time
#print axioms Wells.Spacetime.unit_sweep_distance
#print axioms Wells.Spacetime.timed_crossing_at_every_upper_zero
#print axioms Wells.Spacetime.vertical_time_motion
#print axioms Wells.Spacetime.regular_radial_rest_iff
#print axioms Wells.Spacetime.radial_input_height_is_time
#print axioms Wells.Spacetime.height_radial_rate
#print axioms Wells.Spacetime.height_radial_rate_iff_reflection
#print axioms Wells.Spacetime.upper_confinement_iff_RH
#print axioms Wells.Spacetime.height_radial_rest_at_every_upper_zero_iff_RH
#print axioms Wells.Spacetime.confinement_from_height_timed_crossings_iff_RH

#print axioms Wells.Spacetime.equal_height_speed_identity
#print axioms Wells.Spacetime.speeds_agree_iff_centered
#print axioms Wells.Spacetime.equal_height_speeds_at_every_upper_zero_iff_RH
#print axioms Wells.Spacetime.motion_at_every_positive_zeta_zero
#print axioms Wells.Spacetime.horizontal_offset_from_speeds
#print axioms Wells.Spacetime.four_views_both_directions
#print axioms Wells.Spacetime.speed_for_any_input_direction
#print axioms Wells.Spacetime.same_distance_clock_radial_vertical
#print axioms Wells.Spacetime.unit_radial_contrast_rate
#print axioms Wells.Spacetime.mirror_exchanges_energies
#print axioms Wells.Spacetime.mirror_carries_each_path
#print axioms Wells.Spacetime.mirrored_radial_trace
#print axioms Wells.Spacetime.mirror_signed_radial_rate
#print axioms Wells.Spacetime.symmetry_speed_comparison
