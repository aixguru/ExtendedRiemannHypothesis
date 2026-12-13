module

public import Mathlib
public import Theorem6_FiveD4_ActualZeta

@[expose] public section

/-! The full feedback build retains both orientation lanes of each triangle.
The recorded sequence of permutations can vary by site, triangle, lane and time. -/

open scoped BigOperators

noncomputable section
namespace Wells.FullFlowerTransfer

open FiveD4ActualZeta

/-- The accumulated permutation of a retained orientation lane. -/
def routeAt (route : ℕ → Equiv.Perm (Fin 3)) : ℕ → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | n + 1 => (route n).trans (routeAt route n)

/-- The stationary and moving parts in the original feedback program are p and q. -/
def laneAt (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) : LaneState :=
  fun i => ((p i + p (routeAt route n i)) / 2, (p i - p (routeAt route n i)) / 2)

theorem laneAt_step (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) :
    laneAt p route (n+1) = reciprocal (route n) (laneAt p route n) := by
  funext i
  apply Prod.ext <;> simp [laneAt, routeAt, reciprocal] <;> ring

theorem stationary_and_moving (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3))
    (n : ℕ) (i : Fin 3) :
    let r := laneAt p route n i
    r.1 + r.2 = p i ∧ r.1 - r.2 = p (routeAt route n i) := by
  dsimp [laneAt]
  constructor <;> ring

theorem recover_from_route_history (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3))
    (n : ℕ) (i : Fin 3) :
    let r := laneAt p route n ((routeAt route n).symm i)
    r.1 - r.2 = p i := by
  simpa only [Equiv.apply_symm_apply] using
    (stationary_and_moving p route n ((routeAt route n).symm i)).2

theorem lane_square_balance (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) :
    ∑ i, ((laneAt p route n i).1^2 + (laneAt p route n i).2^2) = ∑ i, (p i)^2 := by
  have hp := Equiv.sum_comp (routeAt route n) (fun i => (p i)^2)
  calc
    _ = ∑ i, ((p i)^2 / 2 + (p (routeAt route n i))^2 / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [laneAt]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hp]
      ring

/-- Each section keeps both lanes in four incident triangles for each of its roots. -/
def sectionLane (axes : Finset Axis) (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3))
    (n : ℕ) (i : Fin 3) (k : Axis) : ℝ × ℝ :=
  if k ∈ containingSections axes then laneAt (fun j => p j / 8) route n i else 0

/-- Each triangle occurs in two sections. The divisor also accounts for the
four versus six triangles incident to each root. -/
theorem all_five_sections_reconstruct_lane (axes : Finset Axis) (ha : axes.card = 3)
    (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) (i : Fin 3) :
    (1/3 : ℝ) • (∑ k, sectionLane axes p route n i k) = laneAt (fun j => p j / 12) route n i := by
  classical
  unfold sectionLane
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun k => k ∈ containingSections axes) = containingSections axes := by
    ext k
    simp
  rw [hf, Finset.sum_const, containing_sections_card, ha, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  apply Prod.ext <;> simp [laneAt, smul_eq_mul] <;> ring

theorem no_lane_reconstruction_residual (axes : Finset Axis) (ha : axes.card = 3)
    (p : Fin 3 → ℝ) (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) (i : Fin 3) :
    (1/3 : ℝ) • (∑ k, sectionLane axes p route n i k) -
      laneAt (fun j => p j / 12) route n i = 0 := by
  rw [all_five_sections_reconstruct_lane axes ha, sub_self]

/-- Each contribution uses the magnitude of its entry and a common gross total. -/
def contribution {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : ℝ :=
  |v i| / ∑ j, |v j|

theorem contribution_unit_interval {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    0 ≤ contribution v i ∧ contribution v i ≤ 1 := by
  classical
  let G := ∑ j, |v j|
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => abs_nonneg (v j)
  have hi : |v i| ≤ G := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  change 0 ≤ |v i| / G ∧ |v i| / G ≤ 1
  refine ⟨div_nonneg (abs_nonneg _) hG, ?_⟩
  by_cases h : G = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne hG (Ne.symm h))).mpr hi

theorem contribution_gross_is_one {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : 0 < ∑ j, |v j|) : ∑ i, contribution v i = 1 := by
  unfold contribution
  rw [← Finset.sum_div, div_self h.ne']

theorem positive_seed_lane_comparison (p : Fin 3 → ℝ) (hp : ∀ i, 0 < p i)
    (route : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) (i : Fin 3) :
    let r := laneAt p route n i
    r.2^2 < r.1^2 := by
  dsimp [laneAt]
  nlinarith only [mul_pos (hp i) (hp (routeAt route n i))]

#print axioms Wells.FullFlowerTransfer.laneAt_step
#print axioms Wells.FullFlowerTransfer.recover_from_route_history
#print axioms Wells.FullFlowerTransfer.lane_square_balance
#print axioms Wells.FullFlowerTransfer.all_five_sections_reconstruct_lane
#print axioms Wells.FullFlowerTransfer.no_lane_reconstruction_residual
#print axioms Wells.FullFlowerTransfer.contribution_unit_interval
#print axioms Wells.FullFlowerTransfer.contribution_gross_is_one
#print axioms Wells.FullFlowerTransfer.positive_seed_lane_comparison

end Wells.FullFlowerTransfer
