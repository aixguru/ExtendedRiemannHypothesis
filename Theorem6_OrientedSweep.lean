module

public import Mathlib
public import Theorem6_HasseTail

@[expose] public section

/-! # The two senses of traversal and the coherent four-route observation
The geometric angle is a point of the circle in (5a). Sections 13–14 of
The Absolute Value Phase Machine give the four-coordinate observations at P2 and P6.
The parity split of the Hasse rows is the one in the Pascal corridor checkpoint.
-/
open Complex Filter
open scoped Topology BigOperators ComplexConjugate
open Wells.Current Wells.HeightShift Wells.HasseTail Wells.XiHadamard

noncomputable section
namespace Wells.OrientedSweep

/-- Projection of the critical slice. The angle is retained by the domain. -/
def project (y : ℝ) (_z : Real.Angle) : ℂ := 1/2 + (y:ℂ)*I

theorem opposite_sweeps_project (y : ℝ) (z t : Real.Angle) :
    project y (z+t) = project y (z-t) ∧ 1-conj (project y z) = project y z := by
  refine ⟨rfl, ?_⟩
  apply Complex.ext <;> simp [project]
  norm_num

/-- Starting at a pole, the two directions share an angular position exactly
at the starting pole and its antipode during one turn. -/
theorem opposite_angles_meet (z t : Real.Angle) :
    z+t = z-t ↔ t = 0 ∨ t = Real.pi := by
  rw [sub_eq_add_neg, add_left_cancel_iff, Real.Angle.eq_neg_self_iff]

theorem projects_iff (s : ℂ) :
    (∃ y z, project y z = s) ↔ s.re = 1/2 := by
  constructor
  · rintro ⟨y,z,rfl⟩
    simp [project]
  · intro hs
    exact ⟨s.im,0,Complex.ext (by simpa [project] using hs.symm) (by simp [project])⟩

/-- The height remains fixed as the angle runs in either direction. -/
theorem all_zeros_project_iff_RH :
    (∀ q : ℂ, centeredXi q = 0 → ∃ y z, project y z = 1/2 + q) ↔ RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  simp only [projects_iff, add_re, div_ofNat_re, one_re]
  constructor <;> intro h q hq <;> specialize h q hq <;> linarith

/-- With total work normalized over the four approaches, equal splitting at each
pole gives one quarter per approach in that normalization. -/
theorem balanced_four_quarters (cw2 ccw2 cw6 ccw6 : ℝ)
    (h2 : cw2+ccw2 = 1/2) (h6 : cw6+ccw6 = 1/2)
    (d2 : cw2 = ccw2) (d6 : cw6 = ccw6) :
    cw2 = 1/4 ∧ ccw2 = 1/4 ∧ cw6 = 1/4 ∧ ccw6 = 1/4 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Each pole has four coordinate-resolved complex amplitudes. -/
abbrev Routes := Fin 4 → ℂ

def observe (a : Routes) : ℂ := ∑ i, a i

/-- The constant coefficient of the unitary four-point discrete Fourier transform. -/
def zeroMode (a : Routes) : ℂ := observe a/2

/-- Squaring the coherent amplitude includes all four diagonal and twelve
off-diagonal products at the pole. -/
theorem all_sixteen_terms (a : Routes) :
    (normSq (observe a) : ℂ) = ∑ i, ∑ j, a i * conj (a j) := by
  rw [← mul_conj, observe, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem four_route_difference (a₂ a₆ : Routes) :
    normSq (observe a₂) - normSq (observe a₆) =
      4 * (normSq (zeroMode a₂) - normSq (zeroMode a₆)) := by
  simp [zeroMode, map_div₀]
  ring

/-- For any coordinates realizing the manuscript's completed observations,
the four-route expression is exactly the original xi current. -/
theorem reached_four_route_current (q : ℂ) (a₂ a₆ : Routes)
    (h2 : observe a₂ = centeredXi q + deriv centeredXi q)
    (h6 : observe a₆ = centeredXi q - deriv centeredXi q) :
    4 * (normSq (zeroMode a₂) - normSq (zeroMode a₆)) = current centeredXi q := by
  rw [← four_route_difference, h2, h6]
  rfl

/-- The half-turn interchanges the completed observations and reverses their current. -/
theorem current_at_half_turn (q : ℂ) :
    current centeredXi (-q) = -current centeredXi q := by
  have hs := Wells.PhaseHalfTurn.half_turn_swaps_routes q
  have h2 := congrArg Prod.fst hs
  have h6 := congrArg Prod.snd hs
  dsimp only at h2 h6
  rw [current, routeCurrent, h2, h6, current, routeCurrent]
  ring

/-- Section 106: the absolute reading keeps the sign supplied by the orientation
register. Its universal strict closure is equivalent to RH, with the ordinary
xi product as classical background for the implication from RH. -/
theorem oriented_absolute_closure_iff_RH (hp : ClassicalXiProduct) :
    (∀ q : ℂ, q.re ≠ 0 →
      Real.sign q.re * current centeredXi q = |current centeredXi q| ∧
        0 < |current centeredXi q|) ↔ RiemannHypothesis := by
  rw [xi_RH_iff_positive_current hp]
  constructor
  · intro h q hq
    obtain ⟨he,hpos⟩ := h q hq.ne'
    rw [Real.sign_of_pos hq, one_mul] at he
    rwa [he]
  · intro h q hq
    rcases lt_or_gt_of_ne hq with hn | hp'
    · have hneg := h (-q) (by simpa using hn)
      rw [current_at_half_turn] at hneg
      have hc : current centeredXi q < 0 := by linarith
      rw [Real.sign_of_neg hn,abs_of_neg hc,neg_one_mul]
      exact ⟨rfl, hneg⟩
    · have hc := h q hp'
      rw [Real.sign_of_pos hp',abs_of_pos hc,one_mul]
      exact ⟨rfl,hc⟩

/-- Positivity of the recombined readings throughout the right half-strip
already gives the zero-location implication without assuming a product formula. -/
theorem four_route_order_implies_RH (a₂ a₆ : ℂ → Routes)
    (h2 : ∀ q, observe (a₂ q) = centeredXi q + deriv centeredXi q)
    (h6 : ∀ q, observe (a₆ q) = centeredXi q - deriv centeredXi q)
    (horder : ∀ q, InHalfStrip q → normSq (zeroMode (a₆ q)) ≤ normSq (zeroMode (a₂ q))) :
    RiemannHypothesis := by
  apply xi_current_nonneg_implies_RH
  intro q hq
  rw [← reached_four_route_current q (a₂ q) (a₆ q) (h2 q) (h6 q)]
  linarith [horder q hq]

/-- Finite unsigned parity channels. The alternating sign is applied after
the two channels have been counted, and before taking an infinite limit. -/
def channelRow (evenChannel : Bool) (n : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n+1),
    if decide (Even k) = evenChannel then (n.choose k : ℂ)*mode k s else 0)/2^(n+1)

theorem signed_channels_row (n : ℕ) (s : ℂ) :
    channelRow true n s - channelRow false n s = row n s := by
  unfold channelRow row
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rcases Nat.even_or_odd k with h | h
  · simp [h, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

def channel (evenChannel : Bool) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, channelRow evenChannel n s

theorem paired_channels_at_depth (N : ℕ) (s : ℂ) :
    channel true N s - channel false N s = ∑ n ∈ Finset.range N, row n s := by
  simp only [channel, ← Finset.sum_sub_distrib, signed_channels_row]

theorem paired_channels_limit {s : ℂ} (hs : 0<s.re) (h1 : s≠1) :
    Tendsto (fun N => channel true N s - channel false N s) atTop
      (𝓝 ((1-(2:ℂ)^(1-s))*riemannZeta s)) := by
  simpa only [paired_channels_at_depth] using (hasse_eta hs h1).tendsto_sum_nat

theorem paired_channels_at_zeta_zero {s : ℂ} (hs : 0<s.re) (h1 : s≠1)
    (hz : riemannZeta s = 0) :
    Tendsto (fun N => channel true N s - channel false N s) atTop (𝓝 0) := by
  simpa only [hz, mul_zero] using paired_channels_limit hs h1

end Wells.OrientedSweep

#print axioms Wells.OrientedSweep.opposite_sweeps_project
#print axioms Wells.OrientedSweep.opposite_angles_meet
#print axioms Wells.OrientedSweep.projects_iff
#print axioms Wells.OrientedSweep.all_zeros_project_iff_RH
#print axioms Wells.OrientedSweep.balanced_four_quarters
#print axioms Wells.OrientedSweep.all_sixteen_terms
#print axioms Wells.OrientedSweep.four_route_difference
#print axioms Wells.OrientedSweep.reached_four_route_current
#print axioms Wells.OrientedSweep.current_at_half_turn
#print axioms Wells.OrientedSweep.oriented_absolute_closure_iff_RH
#print axioms Wells.OrientedSweep.four_route_order_implies_RH
#print axioms Wells.OrientedSweep.signed_channels_row
#print axioms Wells.OrientedSweep.paired_channels_at_depth
#print axioms Wells.OrientedSweep.paired_channels_limit
#print axioms Wells.OrientedSweep.paired_channels_at_zeta_zero
