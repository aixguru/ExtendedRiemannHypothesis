module

public import Mathlib
public import Theorem6_AppellContribution
public import Theorem6_FiveD4_ActualZeta

@[expose] public section

/-! The full Appell integral written in the five overlapping D₄ sections. -/

open MeasureTheory Set
open scoped Nat

noncomputable section
namespace Wells.IntegratedFiveD4

open AppellContribution FiveD4ActualZeta

def appellCoordinates {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) : Axis → ℝ :=
  ![appellImage c x t, 0, 0, 0, appellImage c x (1-t)]

def rootEnergies (r : ℝ × ℝ) : ℝ × ℝ := ((r.1 / 2)^2, (r.2 / 2)^2)

/-- Each of the two signed-root energies is counted three times across the five sections. -/
def assembledEnergies (v : Axis → ℝ) : ℝ × ℝ :=
  (1/3 : ℝ) • ∑ k : Axis, rootEnergies (signedRootSection v k)

theorem assembledEnergies_eq (v : Axis → ℝ) :
    assembledEnergies v = rootEnergies (assembleSignedRoots v) := by
  have hzero : rootEnergies 0 = 0 := by ext <;> simp [rootEnergies]
  unfold assembledEnergies
  simp_rw [signedRootSection_eq, apply_ite rootEnergies, hzero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, signed_root_copy_count, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, assembleSignedRoots_eq]
  norm_num

/-- Both assembled entries are squared magnitudes. -/
theorem assembledEnergies_nonneg (v : Axis → ℝ) :
    0 ≤ (assembledEnergies v).1 ∧ 0 ≤ (assembledEnergies v).2 := by
  rw [assembledEnergies_eq]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

/-- Reflection of the Appell parameter fixes the even root and negates the odd root. -/
theorem appell_reflection {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) :
    let r := assembleSignedRoots (appellCoordinates c x t)
    assembleSignedRoots (appellCoordinates c x (1-t)) = (r.1, -r.2) := by
  simp [assembleSignedRoots_eq, appellCoordinates, sub_sub_cancel, add_comm, neg_sub]

theorem appell_energy_difference {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) :
    let e := assembledEnergies (appellCoordinates c x t)
    e.1 - e.2 = appellImage c x t * appellImage c x (1-t) := by
  simp only [assembledEnergies_eq, assembleSignedRoots_eq, appellCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.cons_val_fin_one,
    rootEnergies, Prod.fst, Prod.snd]
  change ((appellImage c x t + appellImage c x (1-t))/2)^2 -
    ((appellImage c x t - appellImage c x (1-t))/2)^2 = _
  ring

def integratedDifference {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) : ℝ :=
  ∫ x in Ioi 0, Θ x * (x * ∫ t in (0:ℝ)..1,
    let e := assembledEnergies (appellCoordinates c x t)
    e.1 - e.2)

/-- Integrating the signed difference of the two energies recovers the reflected Appell form. -/
theorem integratedDifference_eq {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) :
    integratedDifference Θ c = ∫ x in Ioi 0, Θ x * reflectedProfile c x := by
  simp_rw [integratedDifference, appell_energy_difference, reflected_profile_eq]

/-- The two energy densities from Section 104 at scale x. -/
def weightedEnergiesAt {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) (x : ℝ) : ℝ × ℝ :=
  let e (t : ℝ) := assembledEnergies (appellCoordinates c x t)
  (Θ x * (x * ∫ t in (0:ℝ)..1, (e t).1), Θ x * (x * ∫ t in (0:ℝ)..1, (e t).2))

def integratedEnergies {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) : ℝ × ℝ :=
  (∫ x in Ioi 0, (weightedEnergiesAt Θ c x).1, ∫ x in Ioi 0, (weightedEnergiesAt Θ c x).2)

/-- With a nonnegative theta density, each integrated phase energy is nonnegative. -/
theorem integratedEnergies_nonneg {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (hΘ : ∀ x ∈ Ioi (0:ℝ), 0 ≤ Θ x) :
    0 ≤ (integratedEnergies Θ c).1 ∧ 0 ≤ (integratedEnergies Θ c).2 := by
  have h (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      0 ≤ (weightedEnergiesAt Θ c x).1 ∧ 0 ≤ (weightedEnergiesAt Θ c x).2 := by
    have hmul (a : ℝ) (ha : 0 ≤ a) := mul_nonneg (hΘ x hx) (mul_nonneg hx.le ha)
    exact ⟨hmul _ (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => (assembledEnergies_nonneg (appellCoordinates c x t)).1)),
      hmul _ (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => (assembledEnergies_nonneg (appellCoordinates c x t)).2))⟩
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (h x hx).1)),
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (h x hx).2))⟩

private theorem innerEnergies_integrable {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    IntervalIntegrable (fun t => (assembledEnergies (appellCoordinates c x t)).1) volume 0 1 ∧
    IntervalIntegrable (fun t => (assembledEnergies (appellCoordinates c x t)).2) volume 0 1 := by
  simp_rw [assembledEnergies_eq, assembleSignedRoots_eq]
  change IntervalIntegrable (fun t => ((appellImage c x t + appellImage c x (1-t))/2)^2) _ _ _ ∧
    IntervalIntegrable (fun t => ((appellImage c x t - appellImage c x (1-t))/2)^2) _ _ _
  have hf : Continuous (appellImage c x) := by unfold appellImage; fun_prop
  constructor <;> apply Continuous.intervalIntegrable <;> fun_prop

/-- The signed Schur comparison is the difference of the two separately integrated energies. -/
theorem integratedDifference_eq_energy_difference {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (h₂ : IntegrableOn (fun x => (weightedEnergiesAt Θ c x).1) (Ioi 0))
    (h₆ : IntegrableOn (fun x => (weightedEnergiesAt Θ c x).2) (Ioi 0)) :
    integratedDifference Θ c = (integratedEnergies Θ c).1 - (integratedEnergies Θ c).2 := by
  unfold integratedEnergies integratedDifference
  rw [← integral_sub h₂ h₆]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [weightedEnergiesAt]
    rw [intervalIntegral.integral_sub (innerEnergies_integrable c x).1 (innerEnergies_integrable c x).2]
    ring

private theorem weighted_square_integrable {N : ℕ} (Θ : ℝ → ℝ)
    (hΘ : ∀ n : ℕ, IntegrableOn (fun x => x^n * Θ x) (Ioi 0))
    (g : Fin N → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    IntegrableOn (fun x => Θ x * (x * ∫ t in (0:ℝ)..1, (∑ i, x^i.val * g i t)^2)) (Ioi 0) := by
  let f (i j : Fin N) (x t : ℝ) := x^(i.val+j.val) * (g i t * g j t)
  have hInt (i j : Fin N) (x : ℝ) : IntervalIntegrable (f i j x) volume 0 1 := by
    have hf : Continuous (f i j x) := continuous_const.mul ((hg i).mul (hg j))
    exact hf.intervalIntegrable _ _
  have hin (x : ℝ) : (∫ t in (0:ℝ)..1, (∑ i, x^i.val * g i t)^2) =
      ∑ i : Fin N, ∑ j : Fin N, x^(i.val+j.val) * (∫ t in (0:ℝ)..1, g i t * g j t) := by
    have he (t : ℝ) : (∑ i : Fin N, x^i.val * g i t)^2 = ∑ i, ∑ j, f i j x t := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [pow_add]; ring
    have hi (i : Fin N) : IntervalIntegrable (fun t => ∑ j : Fin N, f i j x t) volume 0 1 := by
      have heq : (fun t => ∑ j : Fin N, f i j x t) = ∑ j : Fin N, f i j x := by
        ext t
        simp only [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ (fun j _ => hInt i j x)
    simp_rw [he]
    rw [intervalIntegral.integral_finset_sum (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => hInt i j x)]
    simp only [f, intervalIntegral.integral_const_mul]
  have hfn : (fun x => Θ x * (x * ∫ t in (0:ℝ)..1, (∑ i, x^i.val * g i t)^2)) =
      fun x => ∑ i : Fin N, ∑ j : Fin N,
        (∫ t in (0:ℝ)..1, g i t * g j t) * (x^(i.val+j.val+1) * Θ x) := by
    funext x
    simp only [hin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]; ring
  rw [hfn]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (hΘ (i.val+j.val+1)).const_mul _))

/-- Both full phase energies exist whenever the theta-weighted monomials are integrable. -/
theorem weightedEnergies_integrable {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (hΘ : ∀ n : ℕ, IntegrableOn (fun x => x^n * Θ x) (Ioi 0)) :
    IntegrableOn (fun x => (weightedEnergiesAt Θ c x).1) (Ioi 0) ∧
      IntegrableOn (fun x => (weightedEnergiesAt Θ c x).2) (Ioi 0) := by
  let g (ε : ℝ) (i : Fin N) (t : ℝ) := c i * (t^i.val + ε*(1-t)^i.val) / (2 * (i.val !:ℝ))
  have hg (ε : ℝ) (i : Fin N) : Continuous (g ε i) := by unfold g; fun_prop
  have hf (ε x t : ℝ) : (appellImage c x t + ε * appellImage c x (1-t))/2 =
      ∑ i, x^i.val * g ε i t := by
    simp only [appellImage, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, mul_pow]
    ring
  have hf₁ (x t : ℝ) : (assembledEnergies (appellCoordinates c x t)).1 =
      (∑ i, x^i.val * g 1 i t)^2 := by
    rw [assembledEnergies_eq, assembleSignedRoots_eq]
    change ((appellImage c x t + appellImage c x (1-t))/2)^2 = _
    simpa only [one_mul] using congrArg (fun y : ℝ => y^2) (hf 1 x t)
  have hf₂ (x t : ℝ) : (assembledEnergies (appellCoordinates c x t)).2 =
      (∑ i, x^i.val * g (-1) i t)^2 := by
    rw [assembledEnergies_eq, assembleSignedRoots_eq]
    change ((appellImage c x t - appellImage c x (1-t))/2)^2 = _
    simpa only [neg_one_mul, ← sub_eq_add_neg] using congrArg (fun y : ℝ => y^2) (hf (-1) x t)
  simp only [weightedEnergiesAt, hf₁, hf₂]
  exact ⟨weighted_square_integrable Θ hΘ (g 1) (hg 1),
    weighted_square_integrable Θ hΘ (g (-1)) (hg (-1))⟩

theorem integratedDifference_linear (Θ : ℝ → ℝ) (b : ℝ) :
    integratedDifference Θ ![-b, 1] = ∫ x in Ioi 0, x * Θ x * linearReflection x b := by
  have happell (x t : ℝ) : appellImage ![-b, 1] x t = linearAppell x b t := by
    norm_num [appellImage, linearAppell, Fin.sum_univ_two]; ring
  rw [integratedDifference_eq]
  congr 1
  funext x
  rw [← reflected_profile_eq, linearReflection]
  simp_rw [happell]
  ring

#print axioms Wells.IntegratedFiveD4.assembledEnergies_eq
#print axioms Wells.IntegratedFiveD4.assembledEnergies_nonneg
#print axioms Wells.IntegratedFiveD4.appell_reflection
#print axioms Wells.IntegratedFiveD4.appell_energy_difference
#print axioms Wells.IntegratedFiveD4.integratedDifference_eq
#print axioms Wells.IntegratedFiveD4.integratedEnergies_nonneg
#print axioms Wells.IntegratedFiveD4.integratedDifference_eq_energy_difference
#print axioms Wells.IntegratedFiveD4.weightedEnergies_integrable
#print axioms Wells.IntegratedFiveD4.integratedDifference_linear

end Wells.IntegratedFiveD4
