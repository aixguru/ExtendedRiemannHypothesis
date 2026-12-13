module

public import Mathlib
public import Theorem6_D4_ActualZeta

@[expose] public section

/-! # The five D₄ sections of the Flower and their common zeta readout

The Flower has a section for each omitted axis. A root uses two axes and a
balanced triangle uses three. Per triangle, the reciprocal Pascal update
preserves the sum of its two routes and applies a cyclic shift to their
difference. Section ledgers share the same reference and the same seed weight
at every incident root. The actual zeta readout uses the completed
Pascal–Hasse state and the unit radial clock from Theorem6_D4_ActualZeta.
-/

open Complex
open scoped BigOperators

noncomputable section
namespace Wells.FiveD4ActualZeta

abbrev Axis := Fin 5

/-- Section k contains a feature when that feature uses no coordinate on axis k. -/
def containingSections (axes : Finset Axis) : Finset Axis := Finset.univ \ axes

theorem containing_sections_card (axes : Finset Axis) :
    (containingSections axes).card = 5 - axes.card := by
  unfold containingSections
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ axes)]
  simp

theorem flower_and_section_counts (k : Axis) :
    ((Finset.univ : Finset Axis).powersetCard 2).card * 4 = 40 ∧
    ((Finset.univ : Finset Axis).powersetCard 3).card * 8 = 80 ∧
    ((Finset.univ.erase k).powersetCard 2).card * 4 = 24 ∧
    ((Finset.univ.erase k).powersetCard 3).card * 8 = 32 := by
  simp only [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]
  decide

/-- A triangle through a root chooses a third axis and either sign there. -/
theorem triangles_per_root (axes : Finset Axis) (ha : axes.card = 2)
    (k : Axis) (hk : k ∈ containingSections axes) :
    (containingSections axes).card * 2 = 6 ∧
    ((containingSections axes).erase k).card * 2 = 4 := by
  rw [Finset.card_erase_of_mem hk, containing_sections_card, ha]
  decide

def restrictToSection (v : Axis → ℝ) (k : Axis) (i : Axis) : ℝ := if i = k then 0 else v i

theorem overlap_agrees (v : Axis → ℝ) (k l i : Axis) (hk : i ≠ k) (hl : i ≠ l) :
    restrictToSection v k i = restrictToSection v l i := by
  simp [restrictToSection, hk, hl]

private theorem axis_ne_next (i : Axis) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- Agreement on shared axes identifies exactly one common five-axis state. -/
theorem compatible_sections_glue (u : Axis → Axis → ℝ)
    (hzero : ∀ k, u k k = 0)
    (hcommon : ∀ k l i, i ≠ k → i ≠ l → u k i = u l i) :
    ∃! v : Axis → ℝ, ∀ k, u k = restrictToSection v k := by
  let v (i : Axis) := u (i + 1) i
  refine ⟨v, ?_, ?_⟩
  · intro k
    funext i
    by_cases hi : i = k
    · simpa [restrictToSection, hi] using hzero k
    · simp only [restrictToSection, if_neg hi, v]
      exact hcommon k (i + 1) i hi (axis_ne_next i)
  · intro w hw
    funext i
    have h := congrFun (hw (i + 1)) i
    simpa [restrictToSection, axis_ne_next i, v] using h.symm

/-- Restricting the relative reference preserves each score of a root in the section. -/
theorem relative_orientation_score (root h : Axis → ℝ) (k : Axis) (hk : root k = 0) :
    (∑ i : Axis, root i * restrictToSection h k i) = ∑ i : Axis, root i * h i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = k
  · simp [restrictToSection, hi, hk]
  · simp [restrictToSection, hi]

abbrev LaneState := Fin 3 → ℝ × ℝ

/-- One step of the reciprocal update in a single oriented triangle. -/
def reciprocal (cycle : Equiv.Perm (Fin 3)) (q : LaneState) (i : Fin 3) : ℝ × ℝ :=
  let total := (q i).1 + (q i).2
  let diff := (q (cycle i)).1 - (q (cycle i)).2
  ((total + diff) / 2, (total - diff) / 2)

theorem reciprocal_sum_and_difference (cycle : Equiv.Perm (Fin 3)) (q : LaneState) (i : Fin 3) :
    (reciprocal cycle q i).1 + (reciprocal cycle q i).2 = (q i).1 + (q i).2 ∧
    (reciprocal cycle q i).1 - (reciprocal cycle q i).2 = (q (cycle i)).1 - (q (cycle i)).2 := by
  constructor <;> dsimp [reciprocal] <;> ring

private theorem reciprocal_smul (cycle : Equiv.Perm (Fin 3)) (a : ℝ) (q : LaneState) :
    reciprocal cycle (a • q) = a • reciprocal cycle q := by
  funext i
  apply Prod.ext <;> simp only [reciprocal, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals ring

def atStep (cycle : Equiv.Perm (Fin 3)) (q : LaneState) : ℕ → LaneState
  | 0 => q
  | n + 1 => reciprocal cycle (atStep cycle q n)

private theorem atStep_smul (cycle : Equiv.Perm (Fin 3)) (q : LaneState) (a : ℝ) (n : ℕ) :
    atStep cycle (a • q) n = a • atStep cycle q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atStep, ih, reciprocal_smul, atStep]

def laneMoment (weights : Fin 3 → ℝ) (q : LaneState) : ℝ × ℝ := ∑ i, weights i • q i

private theorem laneMoment_smul (weights : Fin 3 → ℝ) (a : ℝ) (q : LaneState) :
    laneMoment weights (a • q) = a • laneMoment weights q := by
  unfold laneMoment
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_smul, mul_comm]

private theorem triangle_copies {L E : Type*} [Fintype L] [AddCommMonoid E]
    (axes : L → Finset Axis) (haxes : ∀ l, (axes l).card = 3) (entry : L → E) :
    ∑ k : Axis, ∑ l ∈ Finset.univ.filter (fun l => k ∈ containingSections (axes l)), entry l =
      ∑ l, (2 : ℕ) • entry l := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun k => k ∈ containingSections (axes l)) =
      containingSections (axes l) := by ext k; simp
  rw [hf, Finset.sum_const, containing_sections_card, haxes l]

def laneOutput (mass : ℝ) (cycle : Equiv.Perm (Fin 3)) (seed : LaneState)
    (weights : Fin 3 → ℝ) (n : ℕ) : ℝ × ℝ :=
  laneMoment weights (atStep cycle (mass • seed) n)

/-- The two raw transferred moments from the five D₄ ledgers recover the full
Flower moments at every step. A tied triangle can supply two lane indices, one
for each orientation with its half-weight seed. Both copies then obey the same
overlap law. -/
theorem reciprocal_transfer_glues {L : Type*} [Fintype L]
    (axes : L → Finset Axis) (haxes : ∀ l, (axes l).card = 3)
    (cycle : L → Equiv.Perm (Fin 3)) (seed : L → LaneState) (weights : L → Fin 3 → ℝ)
    (n : ℕ) :
    (1 / 3 : ℝ) • (∑ k : Axis, ∑ l ∈ Finset.univ.filter (fun l => k ∈ containingSections (axes l)),
      laneOutput (1 / 4) (cycle l) (seed l) (weights l) n) =
      ∑ l, laneOutput (1 / 6) (cycle l) (seed l) (weights l) n := by
  rw [triangle_copies axes haxes, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [laneOutput, atStep_smul, laneMoment_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

def rootAxes : Finset Axis := {0, 4}

theorem signed_root_copy_count : (containingSections rootAxes).card = 3 := by
  rw [containing_sections_card]
  decide

/-- Each signed support is read with the same orientation in all incident sections. -/
def signedRootSection (v : Axis → ℝ) (k : Axis) : ℝ × ℝ :=
  let u := restrictToSection v k
  if k ∈ containingSections rootAxes then (u 0 + u 4, u 0 - u 4) else 0

theorem signedRootSection_eq (v : Axis → ℝ) (k : Axis) :
    signedRootSection v k = if k ∈ containingSections rootAxes then
      (v 0 + v 4, v 0 - v 4) else 0 := by
  by_cases hk : k ∈ containingSections rootAxes
  · have hn := (Finset.mem_sdiff.mp hk).2
    have h0 : (0 : Axis) ≠ k := fun he => hn (he ▸ (by simp [rootAxes] : (0 : Axis) ∈ rootAxes))
    have h4 : (4 : Axis) ≠ k := fun he => hn (he ▸ (by simp [rootAxes] : (4 : Axis) ∈ rootAxes))
    simp [signedRootSection, hk, restrictToSection, h0, h4]
  · simp [signedRootSection, hk]

/-- Summing the five D₄ ledgers and dividing out the three copies recovers both roots. -/
def assembleSignedRoots (v : Axis → ℝ) : ℝ × ℝ :=
  (1 / 3 : ℝ) • ∑ k : Axis, signedRootSection v k

theorem assembleSignedRoots_eq (v : Axis → ℝ) :
    assembleSignedRoots v = (v 0 + v 4, v 0 - v 4) := by
  unfold assembleSignedRoots
  simp_rw [signedRootSection_eq]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun k => k ∈ containingSections rootAxes) =
      containingSections rootAxes := by ext k; simp
  rw [hf, Finset.sum_const, signed_root_copy_count, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- Y and Z occupy axes 1 and 5 as in the Flower readout. The third and fourth
ambient axes are unused by these two readings. -/
def analyticCoordinates (N : ℕ) (q : ℂ) : Axis → ℝ :=
  let u := Wells.D4ActualZeta.sectionCoordinates N q
  ![u 0, u 1, u 2, 0, u 3]

/-- Both roots e₁ + e₅ and e₁ - e₅ have the same support. A ledger contains
their pair precisely when neither axis is omitted. -/
def sectionReadings (N : ℕ) (q : ℂ) (k : Axis) : ℝ × ℝ :=
  signedRootSection (analyticCoordinates N q) k

private theorem section_readings_copy (N : ℕ) (q : ℂ) (k : Axis) :
    sectionReadings N q k = if k ∈ containingSections rootAxes then
      (Wells.D4ActualZeta.rootReading N 1 q, Wells.D4ActualZeta.rootReading N (-1) q) else 0 := by
  simp [sectionReadings, signedRootSection_eq, analyticCoordinates,
    Wells.D4ActualZeta.rootReading, sub_eq_add_neg]

def assembledReadings (N : ℕ) (ρ : ℂ) (t : ℝ) : ℝ × ℝ :=
  (1 / 3 : ℝ) • ∑ k : Axis, sectionReadings N (Wells.D4ActualZeta.centeredRay ρ t) k

theorem assembled_readings_exact (N : ℕ) (ρ : ℂ) :
    assembledReadings N ρ = Wells.D4ActualZeta.readings N ρ := by
  funext t
  unfold assembledReadings Wells.D4ActualZeta.readings
  simp_rw [section_readings_copy]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun k => k ∈ containingSections rootAxes) =
      containingSections rootAxes := by ext k; simp
  rw [hf, Finset.sum_const, signed_root_copy_count, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

def assembledRates (N : ℕ) (ρ : ℂ) : ℝ × ℝ := deriv (assembledReadings N ρ) 0

theorem assembled_rates_at_actual_zero (N : ℕ) (ρ : ℂ)
    (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    HasDerivAt (assembledReadings N ρ)
      (2 * (ρ.im + (ρ.re - 1 / 2)) /
          ((Wells.D4ActualZeta.completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖),
       2 * (ρ.im - (ρ.re - 1 / 2)) /
          ((Wells.D4ActualZeta.completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖)) 0 := by
  rw [assembled_readings_exact]
  exact Wells.D4ActualZeta.both_rates_at_same_zeta_zero N ρ hz hy

private theorem assembled_rates_exact (N : ℕ) (ρ : ℂ) :
    assembledRates N ρ = Wells.D4ActualZeta.rates N ρ := by
  rw [assembledRates, assembled_readings_exact, Wells.D4ActualZeta.rates]

theorem shared_root_rates_agree_on_overlap (N : ℕ) (ρ : ℂ) (k : Axis)
    (hk : k ∈ containingSections rootAxes) :
    deriv (fun t : ℝ => sectionReadings N (Wells.D4ActualZeta.centeredRay ρ t) k) 0 =
      assembledRates N ρ := by
  have h : (fun t : ℝ => sectionReadings N (Wells.D4ActualZeta.centeredRay ρ t) k) =
      Wells.D4ActualZeta.readings N ρ := by
    funext t
    rw [section_readings_copy, if_pos hk]
    rfl
  rw [h, assembled_rates_exact, Wells.D4ActualZeta.rates]

theorem assembled_rate_difference (N : ℕ) (ρ : ℂ)
    (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    (assembledRates N ρ).1 - (assembledRates N ρ).2 =
      4 * (ρ.re - 1 / 2) / ((Wells.D4ActualZeta.completedMultiplicity ρ hz hy : ℝ) * ‖ρ - 1 / 2‖) := by
  rw [assembled_rates_exact]
  exact Wells.D4ActualZeta.rate_difference N ρ hz hy

theorem assembled_rates_equal_iff_critical_line (N : ℕ) (ρ : ℂ)
    (hz : riemannZeta ρ = 0) (hy : 0 < ρ.im) :
    (assembledRates N ρ).1 = (assembledRates N ρ).2 ↔ ρ.re = 1 / 2 := by
  rw [assembled_rates_exact]
  exact Wells.D4ActualZeta.same_zero_rates_equal_iff N ρ hz hy

theorem all_assembled_rates_equal_iff_RH (N : ℕ) :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → (assembledRates N ρ).1 = (assembledRates N ρ).2) ↔
      RiemannHypothesis := by
  simpa only [assembled_rates_exact] using Wells.D4ActualZeta.all_same_zero_rates_equal_iff_RH N

end Wells.FiveD4ActualZeta
end

#print axioms Wells.FiveD4ActualZeta.flower_and_section_counts
#print axioms Wells.FiveD4ActualZeta.triangles_per_root
#print axioms Wells.FiveD4ActualZeta.compatible_sections_glue
#print axioms Wells.FiveD4ActualZeta.relative_orientation_score
#print axioms Wells.FiveD4ActualZeta.reciprocal_sum_and_difference
#print axioms Wells.FiveD4ActualZeta.reciprocal_transfer_glues
#print axioms Wells.FiveD4ActualZeta.assembled_readings_exact
#print axioms Wells.FiveD4ActualZeta.assembled_rates_at_actual_zero
#print axioms Wells.FiveD4ActualZeta.shared_root_rates_agree_on_overlap
#print axioms Wells.FiveD4ActualZeta.assembled_rate_difference
#print axioms Wells.FiveD4ActualZeta.assembled_rates_equal_iff_critical_line
#print axioms Wells.FiveD4ActualZeta.all_assembled_rates_equal_iff_RH
