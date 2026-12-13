module

public import Mathlib
public import Theorem6_MeridianCrossing

@[expose] public section

/-! # Every angular crossing of Z = 0
The angular sweep is global and has two choices of orientation. The completed
xi state has a local angular path through each of its zeros in either
orientation. The local angle of each such path is zero at its given zero.
-/

open Complex Filter
open scoped Topology
open Wells.XiHadamard Wells.FullView Wells.Meridian Wells.MeridianCrossing

noncomputable section
namespace Wells.EveryCrossing

private theorem coordinates {d : ℝ} (hd : d = 1 ∨ d = -1) (θ : ℝ) :
    xy (arc (d * θ)) = (-Real.cos θ, 0) ∧ arc (d * θ) 2 = d * Real.sin θ := by
  change (-Real.cos (d * θ), (0 : ℝ)) = _ ∧ Real.sin (d * θ) = _
  rcases hd with rfl | rfl <;> simp

/-- The full list of crossings, including negative angles and repeated turns. -/
theorem crossing_angles {d : ℝ} (hd : d = 1 ∨ d = -1) (θ : ℝ) :
    arc (d * θ) 2 = 0 ↔ ∃ k : ℤ, (k : ℝ) * Real.pi = θ := by
  rw [(coordinates hd θ).2, ← Real.sin_eq_zero_iff]
  rcases hd with rfl | rfl <;> simp

/-- At each crossing the planar velocity vanishes and the signed angular
Z-velocity has absolute value one. -/
theorem velocity_at_every_crossing {d θ : ℝ} (hd : d = 1 ∨ d = -1)
    (hz : arc (d * θ) 2 = 0) :
    HasDerivAt (fun t => xy (arc (d * t))) (0, 0) θ ∧
    HasDerivAt (fun t => arc (d * t) 2) (d * Real.cos θ) θ ∧
    |d * Real.cos θ| = 1 := by
  have hs : Real.sin θ = 0 := Real.sin_eq_zero_iff.mpr ((crossing_angles hd θ).mp hz)
  have hc : HasDerivAt (fun t => -Real.cos t) 0 θ := by
    have h := (Real.hasDerivAt_cos θ).neg
    change HasDerivAt (fun t => -Real.cos t) _ θ at h
    simpa [hs] using h
  constructor
  · simpa only [(coordinates hd _).1] using hc.prodMk (hasDerivAt_const θ (0 : ℝ))
  constructor
  · simpa only [(coordinates hd _).2] using (Real.hasDerivAt_sin θ).const_mul d
  · rcases Real.sin_eq_zero_iff_cos_eq.mp hs with h | h <;>
      rcases hd with rfl | rfl <;> simp [h]

/-- Every genuine centered xi zero admits a local input path in either
orientation. Along it the actual completed state traces the meridian, its
planar projection is stationary at the crossing, and the Z component crosses
with the specified sign. There is no hypothesis on the real part or height. -/
theorem local_crossing_at_every_xi_zero (p : Zero) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ q : ℝ → ℂ, q 0 = p.1 ∧ ContinuousAt q 0 ∧
      (∀ᶠ t in 𝓝 0, state (q t) = arc (d * t)) ∧
      HasDerivAt (fun t => xy (state (q t))) (0, 0) 0 ∧
      HasDerivAt (fun t => state (q t) 2) d 0 ∧
      (∀ᶠ t in 𝓝 0, (0 < state (q t) 2 ↔ 0 < d * t) ∧
        (state (q t) 2 < 0 ↔ d * t < 0)) := by
  obtain ⟨f, hf, hdf, hstate⟩ := angular_lift p
  have ht : Tendsto (fun t : ℝ => d * t) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => d * t) := by fun_prop
    simpa only [mul_zero] using h.tendsto 0
  have heq := ht.eventually hstate
  have hzero : arc (d * 0) 2 = 0 := by rw [(coordinates hd 0).2]; simp
  obtain ⟨hxy, hz, _⟩ := velocity_at_every_crossing hd hzero
  refine ⟨fun t => f (d*t), by simpa using hf, ?_, heq, ?_, ?_, ?_⟩
  · simpa [ContinuousAt, Function.comp_def] using hdf.continuousAt.tendsto.comp ht
  · exact hxy.congr_of_eventuallyEq (heq.mono fun _ h => congrArg xy h)
  · exact (by simpa using hz : HasDerivAt (fun t => arc (d*t) 2) d 0).congr_of_eventuallyEq
      (heq.mono fun _ h => congrArg (fun P : Wells.SphericalObserver.Space => P 2) h)
  · filter_upwards [heq, ht.eventually (eventually_gt_nhds (neg_lt_zero.mpr Real.pi_pos)),
        ht.eventually (eventually_lt_nhds Real.pi_pos)] with t he hl hu
    rw [he]
    exact signed_crossing (d*t) hl hu

end Wells.EveryCrossing
end

#print axioms Wells.EveryCrossing.crossing_angles
#print axioms Wells.EveryCrossing.velocity_at_every_crossing
#print axioms Wells.EveryCrossing.local_crossing_at_every_xi_zero
