module

public import Mathlib
public import Theorem6_Meridian

@[expose] public section

/-! # A stationary planar projection and a signed meridian crossing
The planar projection here discards the Z coordinate of the Y=0 meridian.
The input path in the analytic lift has angular parameter θ. -/
open Complex Filter Set
open scoped Topology
open Wells.Current Wells.XiHadamard Wells.SphericalObserver Wells.FullView Wells.Meridian

noncomputable section
namespace Wells.MeridianCrossing

def xy (P : Space) : ℝ × ℝ := (P 0,P 1)

theorem opposite_views (θ : ℝ) :
    xy (arc (-θ)) = xy (arc θ) ∧ arc (-θ) 2 = -(arc θ 2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := both_directions θ
  exact ⟨Prod.ext h₃ (h₂.trans h₁.symm),h₄⟩

theorem angular_velocity :
    HasDerivAt (fun θ => xy (arc θ)) (0,0) 0 ∧
    HasDerivAt (fun θ => arc θ 2) 1 0 ∧ HasDerivAt (fun θ : ℝ => arc (-θ) 2) (-1) 0 := by
  have hc : HasDerivAt (fun θ : ℝ => -Real.cos θ) 0 0 := by
    have hd := (Real.hasDerivAt_cos 0).neg
    change HasDerivAt (fun θ : ℝ => -Real.cos θ) _ 0 at hd
    simpa using hd
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  refine ⟨hc.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)),hs,?_⟩
  change HasDerivAt (fun θ : ℝ => Real.sin (-θ)) (-1) 0
  have hd := hs.neg
  change HasDerivAt (fun θ : ℝ => -Real.sin θ) (-1) 0 at hd
  simpa only [Real.sin_neg] using hd

theorem signed_crossing (θ : ℝ) (hl : -Real.pi<θ) (hu : θ<Real.pi) :
    (0<arc θ 2 ↔ 0<θ) ∧ (arc θ 2<0 ↔ θ<0) := by
  change (0<Real.sin θ ↔ 0<θ) ∧ (Real.sin θ<0 ↔ θ<0)
  rcases lt_trichotomy θ 0 with hn|hz|hp
  · have hs : Real.sin θ<0 := Real.sin_neg_of_neg_of_neg_pi_lt hn hl
    simp [hs, hn, not_lt_of_ge (le_of_lt hs), not_lt_of_ge (le_of_lt hn)]
  · simp [hz]
  · have hs := Real.sin_pos_of_pos_of_lt_pi hp hu
    simp [hs, hp, not_lt_of_ge (le_of_lt hs), not_lt_of_ge (le_of_lt hp)]

/-- The third component of the completed sphere is the paper's normalized
phase difference, including its reduced value at a multiple zero. -/
theorem z_is_contribution (q : ℂ) : state q 2 = Wells.CompletedReadout.contrast q := by
  by_cases h : centeredXi q≠0 ∨ deriv centeredXi q≠0
  · change stateOf _ _ 2 = _
    rw [from_completed_pair _ _ h]
    rfl
  · push_neg at h
    let p : Zero := ⟨q,h.1⟩
    change state p.1 2 = Wells.CompletedReadout.contrast p.1
    rw [state_at_zero,Wells.CompletedReadout.contrast_at_zero]
    rfl

/-- Parametrize the previously constructed actual analytic lift by the
same angle as the observer. The local input derivative is m/2. -/
theorem angular_lift (p : Zero) :
    ∃ q : ℝ → ℂ, q 0=p.1 ∧ HasDerivAt q ((multiplicity p:ℂ)/2) 0 ∧
      ∀ᶠ θ in 𝓝 0, state (q θ)=arc θ := by
  obtain ⟨f,hf,hdf,hpath⟩ := local_sweep p
  let u : ℝ → ℝ := fun θ => θ/2
  have hu : HasDerivAt u (1/2) 0 := (hasDerivAt_id (0:ℝ)).div_const 2
  have ht : HasDerivAt (fun θ : ℝ => Real.tan (u θ)) (1/2) 0 := by
    have hd : HasDerivAt Real.tan 1 (u 0) := by
      simpa [u] using Real.hasDerivAt_tan (x := 0) (by simp)
    simpa only [Function.comp_def, one_mul] using hd.comp 0 hu
  refine ⟨fun θ => f (Real.tan (u θ)),by simpa [u] using hf,?_,?_⟩
  · have hd : HasDerivAt f (multiplicity p:ℂ) (Real.tan (u 0)) := by simpa [u] using hdf
    convert hd.scomp 0 ht using 1 <;>
      first | rfl | simp [Function.comp_def, div_eq_mul_inv, Algebra.smul_def, mul_comm]
  · have hlim : Tendsto (fun θ => Real.tan (u θ)) (𝓝 0) (𝓝 0) := by
      simpa [u] using ht.continuousAt.tendsto
    have hcos : ContinuousAt (fun θ => Real.cos (u θ)) 0 := Real.continuous_cos.continuousAt.comp hu.continuousAt
    filter_upwards [hlim.eventually hpath,hcos.eventually_ne (by simp [u] : Real.cos (u 0)≠0)] with θ he hc
    rw [he,arc_from_real_chart _ hc,show 2*u θ=θ by dsimp [u];ring]

theorem stationary_view_and_crossing_at_zero (p : Zero) :
    ∃ q : ℝ → ℂ, q 0=p.1 ∧ HasDerivAt q ((multiplicity p:ℂ)/2) 0 ∧
      HasDerivAt (fun θ => xy (state (q θ))) (0,0) 0 ∧
      HasDerivAt (fun θ => Wells.CompletedReadout.contrast (q θ)) 1 0 ∧
      (∀ᶠ θ in 𝓝 0, (0<Wells.CompletedReadout.contrast (q θ) ↔ 0<θ) ∧
        (Wells.CompletedReadout.contrast (q θ)<0 ↔ θ<0)) := by
  obtain ⟨q,hq,hd,hpath⟩ := angular_lift p
  refine ⟨q,hq,hd,?_,?_,?_⟩
  · exact angular_velocity.1.congr_of_eventuallyEq (hpath.mono fun _ he => congrArg xy he)
  · exact angular_velocity.2.1.congr_of_eventuallyEq (hpath.mono fun θ he => by
      simpa only [←z_is_contribution] using congrArg (fun P : Space => P 2) he)
  · filter_upwards [hpath,eventually_gt_nhds (neg_lt_zero.mpr Real.pi_pos),
      eventually_lt_nhds Real.pi_pos] with θ he hl hu
    rw [←z_is_contribution,he]
    exact signed_crossing θ hl hu


/-- Equation (8), continued by the reduced half-shares when both raw
energies vanish at the same input. -/
def phaseShares (q : ℂ) : ℝ × ℝ :=
  if Wells.CompletedReadout.total q=0 then (1/2,1/2) else Wells.RadialReturn.shares q

theorem shares_from_z (q : ℂ) :
    phaseShares q = ((1+state q 2)/2,(1-state q 2)/2) := by
  rw [z_is_contribution]
  by_cases h : Wells.CompletedReadout.total q=0
  · simp [phaseShares,h,Wells.CompletedReadout.contrast]
  · rw [phaseShares,if_neg h]
    change (energyTwo q / Wells.CompletedReadout.total q,
        energySix q / Wells.CompletedReadout.total q) = _
    have hc : Wells.CompletedReadout.contrast q = (energyTwo q-energySix q)/Wells.CompletedReadout.total q := rfl
    rw [hc]
    apply Prod.ext
    · change energyTwo q / _=_
      field_simp [h]
      unfold Wells.CompletedReadout.total
      ring
    · change energySix q / _=_
      field_simp [h]
      unfold Wells.CompletedReadout.total
      ring

theorem angular_contributions_at_zero (p : Zero) :
    ∃ q : ℝ → ℂ, q 0=p.1 ∧ HasDerivAt q ((multiplicity p:ℂ)/2) 0 ∧
      ∀ᶠ θ in 𝓝 0, xy (state (q θ))=(-Real.cos θ,0) ∧
        phaseShares (q θ)=((1+Real.sin θ)/2,(1-Real.sin θ)/2) := by
  obtain ⟨q,hq,hd,hpath⟩ := angular_lift p
  refine ⟨q,hq,hd,?_⟩
  filter_upwards [hpath] with θ hh
  rw [shares_from_z,hh]
  exact ⟨rfl,rfl⟩

/-- The radial trace in (31a) uses the original centered input direction p. -/
theorem radial_contrast_speed (p : Zero) :
    HasDerivAt (fun h : ℝ => Wells.CompletedReadout.contrast (p.1+h*p.1))
      (2*p.1.re/(multiplicity p:ℝ)) 0 := by
  have h := projected_velocity p p.1 0 0 1
  have axis (P : Space) : observe (vec 0 0 1) P=P 2 := by
    simp [observe,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm]
  simp_rw [axis, z_is_contribution] at h
  simpa using h

theorem radial_contrast_stationary_iff (p : Zero) :
    deriv (fun h : ℝ => Wells.CompletedReadout.contrast (p.1+h*p.1)) 0=0 ↔ p.1.re=0 := by
  rw [(radial_contrast_speed p).deriv]
  have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
  simp [hm]

end Wells.MeridianCrossing
end

#print axioms Wells.MeridianCrossing.opposite_views
#print axioms Wells.MeridianCrossing.angular_velocity
#print axioms Wells.MeridianCrossing.signed_crossing
#print axioms Wells.MeridianCrossing.z_is_contribution
#print axioms Wells.MeridianCrossing.angular_lift
#print axioms Wells.MeridianCrossing.stationary_view_and_crossing_at_zero
#print axioms Wells.MeridianCrossing.shares_from_z
#print axioms Wells.MeridianCrossing.angular_contributions_at_zero
#print axioms Wells.MeridianCrossing.radial_contrast_speed
#print axioms Wells.MeridianCrossing.radial_contrast_stationary_iff
