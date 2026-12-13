module

public import Mathlib
public import Theorem6_FullFlowerTransfer
public import Theorem6_ThetaResidualCriterion

@[expose] public section

/-! The full Flower transfer for the reflected Appell input.
The stationary amplitude and its axial variation supply one shared seed at every root.
-/

open MeasureTheory Set
open scoped BigOperators Polynomial

noncomputable section
namespace Wells.FullFlowerTheta

open FiveD4ActualZeta FullFlowerTransfer IntegratedFiveD4 AppellContribution

/-- Each triple of axes supports eight balanced triangles. -/
def triangleAxes : Fin 10 → Finset Axis :=
  ![{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4},
    {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}]

theorem triangleAxes_card (k : Fin 10) : (triangleAxes k).card = 3 := by
  fin_cases k <;> decide

/-- Signs on the three axes determine the roots s₀e₀−s₁e₁, s₁e₁−s₂e₂ and s₂e₂−s₀e₀. -/
def triangleSigns : Fin 8 → Fin 3 → ℝ :=
  ![![-1,-1,-1], ![-1,-1,1], ![-1,1,-1], ![-1,1,1],
    ![1,-1,-1], ![1,-1,1], ![1,1,-1], ![1,1,1]]

def advance : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv := by decide
  right_inv := by decide

@[simp] private theorem advance_zero : advance 0 = 1 := rfl
@[simp] private theorem advance_one : advance 1 = 2 := rfl
@[simp] private theorem advance_two : advance 2 = 0 := rfl
@[simp] private theorem reverse_zero : advance.symm 0 = 2 := rfl
@[simp] private theorem reverse_one : advance.symm 1 = 0 := rfl
@[simp] private theorem reverse_two : advance.symm 2 = 1 := rfl

@[simp] private theorem triple_zero {α : Type*} (x y z : α) : ![x,y,z] (0:Fin 3) = x := rfl
@[simp] private theorem triple_one {α : Type*} (x y z : α) : ![x,y,z] (1:Fin 3) = y := rfl
@[simp] private theorem triple_two {α : Type*} (x y z : α) : ![x,y,z] (2:Fin 3) = z := rfl

/-- The projection of each signed root on the reference vector (1,1,1,1,1). -/
def axialScore (s : Fin 8) (i : Fin 3) : ℝ := triangleSigns s i - triangleSigns s (advance i)

def signedSeed (a b : ℝ) (s : Fin 8) (i : Fin 3) : ℝ := a + b * axialScore s i

def turn (reverse : Bool) : Equiv.Perm (Fin 3) := if reverse then advance.symm else advance

abbrev Turns := Fin 10 → Fin 8 → Bool → Bool

/-- Sum the squared readings after a native turn, with all five sections reconstructed. -/
def laneSquares (a b : ℝ) (k : Fin 10) (s : Fin 8) (reverse : Bool) : ℝ × ℝ :=
  ∑ i : Fin 3,
    let r := (1/3 : ℝ) • ∑ j : Axis,
      sectionLane (triangleAxes k) (signedSeed a b s) (fun _ => turn reverse) 1 i j
    (r.1^2, r.2^2)

private theorem turnedSquares (p : Fin 3 → ℝ) (reverse : Bool) :
    (∑ i : Fin 3,
       let r := laneAt p (fun _ => turn reverse) 1 i
       (r.1^2, r.2^2)) =
    let T := (p 0)^2 + (p 1)^2 + (p 2)^2
    let D := p 0 * p 1 + p 1 * p 2 + p 2 * p 0
    ((T+D)/2, (T-D)/2) := by
  cases reverse <;> apply Prod.ext <;>
    norm_num [Fin.sum_univ_three, laneAt, routeAt, turn, Prod.fst_add, Prod.snd_add] <;> ring

private theorem laneSquares_eq (a b : ℝ) (k : Fin 10) (s : Fin 8) (reverse : Bool) :
    laneSquares a b k s reverse =
      if s.val = 0 ∨ s.val = 7 then (a^2/48, 0) else ((3*a^2+2*b^2)/144, b^2/24) := by
  unfold laneSquares
  simp_rw [all_five_sections_reconstruct_lane (triangleAxes k) (triangleAxes_card k)]
  rw [turnedSquares]
  fin_cases s <;> apply Prod.ext <;>
    norm_num [signedSeed, axialScore, triangleSigns] <;> ring

/-- Both lanes of all eighty triangles contribute at the same scale and reflection input. -/
def flowerSquares (a b : ℝ) (directions : Turns) : ℝ × ℝ :=
  (3/10 : ℝ) • ∑ k : Fin 10, ∑ s : Fin 8,
    (laneSquares a b k s (directions k s false) + laneSquares a b k s (directions k s true))

theorem flowerSquares_eq (a b : ℝ) (directions : Turns) :
    flowerSquares a b directions = (a^2+b^2/2, (3/2)*b^2) := by
  unfold flowerSquares
  simp_rw [laneSquares_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  apply Prod.ext <;>
    norm_num [Fin.sum_univ_succ, Fin.val_succ, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

def fullFlowerReadings {N : ℕ} (c : Fin N → ℝ) (directions : Turns) (x t : ℝ) : ℝ × ℝ :=
  let u := appellImage c x t
  let v := appellImage c x (1-t)
  flowerSquares ((u+v)/2) ((u-v)/2) directions

theorem fullFlowerReadings_eq {N : ℕ} (c : Fin N → ℝ) (directions : Turns) (x t : ℝ) :
    let r := assembledEnergies (appellCoordinates c x t)
    fullFlowerReadings c directions x t = (r.1+r.2/2, (3/2)*r.2) := by
  dsimp only
  rw [fullFlowerReadings, flowerSquares_eq, assembledEnergies_eq, assembleSignedRoots_eq]
  rfl

/-- Reflection preserves the squared magnitudes and exchanges the signed axial inputs. -/
theorem fullFlower_reflection {N : ℕ} (c : Fin N → ℝ) (u v : Turns) (x t : ℝ) :
    fullFlowerReadings c v x (1-t) = fullFlowerReadings c u x t := by
  simp_rw [fullFlowerReadings, flowerSquares_eq, sub_sub_cancel]
  apply Prod.ext <;> dsimp only <;> ring

def fullFlowerDensity {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (directions : ℝ → ℝ → Turns) (x : ℝ) : ℝ × ℝ :=
  let r (t : ℝ) := fullFlowerReadings c (directions x t) x t
  (Θ x * (x * ∫ t in (0:ℝ)..1, (r t).1), Θ x * (x * ∫ t in (0:ℝ)..1, (r t).2))

private theorem inner_appell_integrable {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    IntervalIntegrable (fun t => (assembledEnergies (appellCoordinates c x t)).1) volume 0 1 ∧
    IntervalIntegrable (fun t => (assembledEnergies (appellCoordinates c x t)).2) volume 0 1 := by
  simp_rw [assembledEnergies_eq, assembleSignedRoots_eq]
  change IntervalIntegrable (fun t => ((appellImage c x t + appellImage c x (1-t))/2)^2) _ _ _ ∧
    IntervalIntegrable (fun t => ((appellImage c x t - appellImage c x (1-t))/2)^2) _ _ _
  have hf : Continuous (appellImage c x) := by unfold appellImage; fun_prop
  constructor <;> apply Continuous.intervalIntegrable <;> fun_prop

theorem fullFlowerDensity_eq {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (directions : ℝ → ℝ → Turns) (x : ℝ) :
    let e := weightedEnergiesAt Θ c x
    fullFlowerDensity Θ c directions x = (e.1+e.2/2, (3/2)*e.2) := by
  dsimp only [fullFlowerDensity, weightedEnergiesAt]
  simp_rw [fullFlowerReadings_eq]
  obtain ⟨hi, hj⟩ := inner_appell_integrable c x
  apply Prod.ext
  · dsimp only
    simp_rw [div_eq_mul_inv _ (2:ℝ), mul_comm _ ((2:ℝ)⁻¹)]
    rw [intervalIntegral.integral_add hi (hj.const_mul _), intervalIntegral.integral_const_mul]
    ring
  · dsimp only
    rw [intervalIntegral.integral_const_mul]
    ring

def fullFlowerIntegrated {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ)
    (directions : ℝ → ℝ → Turns) : ℝ × ℝ :=
  (∫ x in Ioi 0, (fullFlowerDensity Θ c directions x).1,
    ∫ x in Ioi 0, (fullFlowerDensity Θ c directions x).2)

open XiHadamard ThetaSpectrum

/-- The full ledger reproduces the signed comparison with the actual xi theta kernel.
The quadratic readouts differ from the Appell readouts by the same balanced term. -/
theorem xi_fullFlower_integrated_eq {N : ℕ}
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    (c : Fin N → ℝ) (directions : ℝ → ℝ → Turns) :
    let e := integratedEnergies xiTheta c
    fullFlowerIntegrated xiTheta c directions = (e.1+e.2/2, (3/2)*e.2) := by
  obtain ⟨hi, hj⟩ := weightedEnergies_integrable xiTheta c (xiTheta_monomial_integrable hsum)
  dsimp only [fullFlowerIntegrated, integratedEnergies]
  simp_rw [fullFlowerDensity_eq]
  apply Prod.ext
  · dsimp only
    simp_rw [div_eq_mul_inv _ (2:ℝ), mul_comm _ ((2:ℝ)⁻¹)]
    rw [integral_add hi (hj.const_mul _), integral_const_mul]
  · exact integral_const_mul _ _

/-- Recover both Appell energies by removing the common term in the full ledger. -/
theorem xi_fullFlower_recovers_theta_energies {N : ℕ}
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    (c : Fin N → ℝ) (directions : ℝ → ℝ → Turns) :
    let f := fullFlowerIntegrated xiTheta c directions
    integratedEnergies xiTheta c = (f.1-f.2/3, (2/3)*f.2) := by
  dsimp only
  rw [xi_fullFlower_integrated_eq hsum]
  apply Prod.ext <;> dsimp only <;> ring

/-- This is the comparison on the actual zero divisor after every theta scale is integrated. -/
theorem xi_fullFlower_difference_spectrum {N : ℕ}
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    (c : Fin N → ℝ) (directions : ℝ → ℝ → Turns) :
    let f := fullFlowerIntegrated xiTheta c directions
    f.1-f.2 = ∑' q : Upper,
      divisorWeight q * (((divisorRate q)⁻¹ * complexPolynomial c (divisorRate q)⁻¹)^2).re := by
  obtain ⟨hi, hj⟩ := weightedEnergies_integrable xiTheta c (xiTheta_monomial_integrable hsum)
  dsimp only
  rw [xi_fullFlower_integrated_eq hsum]
  dsimp only
  calc
    _ = (integratedEnergies xiTheta c).1 - (integratedEnergies xiTheta c).2 := by ring
    _ = integratedDifference xiTheta c :=
      (integratedDifference_eq_energy_difference xiTheta c hi hj).symm
    _ = _ := xi_full_theta_spectral_form hsum c

/-- With nonnegative Appell energies, strict majority of the full ledger is
equivalent to strict majority of the theta-weighted reflected energies. -/
theorem xi_fullFlower_majority_iff {N : ℕ}
    (hsum : Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2))
    (c : Fin N → ℝ) (directions : ℝ → ℝ → Turns)
    (hminus : 0 ≤ (integratedEnergies xiTheta c).2)
    (hpos : 0 < (integratedEnergies xiTheta c).1 + (integratedEnergies xiTheta c).2) :
    let f := fullFlowerIntegrated xiTheta c directions
    let e := integratedEnergies xiTheta c
    1/2 < f.1/(f.1+f.2) ↔ 1/2 < e.1/(e.1+e.2) := by
  dsimp only
  rw [xi_fullFlower_integrated_eq hsum c directions]
  dsimp only
  have htotal : 0 < (integratedEnergies xiTheta c).1 + (integratedEnergies xiTheta c).2/2 +
      3/2 * (integratedEnergies xiTheta c).2 := by linarith
  rw [lt_div_iff₀ htotal, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Normalize the two nonnegative energies using their common total. -/
private theorem majority_iff_order (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1/2 < a/(a+b) ↔ b < a := by
  by_cases h : 0 < a+b
  · rw [lt_div_iff₀ h]
    constructor <;> intro h' <;> linarith
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    norm_num [ha0, hb0]

open ThetaResidualCriterion

def xiFullFlowerEnergies (p : ℝ[X]) (directions : ℝ → ℝ → Turns) : ℝ × ℝ :=
  fullFlowerIntegrated xiTheta (fun i : Fin (p.natDegree+1) => p.coeff i) directions

/-- The normalized comparison over every nonzero residual in the full Flower.
The actual theta density is assumed nonnegative, as in the energy formulation. -/
theorem xi_all_fullFlower_majority_iff_RH [Infinite Upper]
    (hsum : Summable (fun q : Zero => (XiHadamard.multiplicity q : ℝ) / ‖q.1‖^2))
    (hΘ : ∀ x ∈ Ioi (0:ℝ), 0 ≤ xiTheta x) (directions : ℝ → ℝ → Turns) :
    (∀ p : ℝ[X], p ≠ 0 →
      let f := xiFullFlowerEnergies p directions
      1/2 < f.1/(f.1+f.2)) ↔ RiemannHypothesis := by
  rw [← all_residual_strict_order_iff_RH hsum]
  have h (p : ℝ[X]) :
      let f := xiFullFlowerEnergies p directions
      1/2 < f.1/(f.1+f.2) ↔ (xiResidualEnergies p).2 < (xiResidualEnergies p).1 := by
    dsimp only [xiFullFlowerEnergies, xiResidualEnergies]
    rw [xi_fullFlower_integrated_eq hsum]
    dsimp only
    obtain ⟨ha, hb⟩ := integratedEnergies_nonneg xiTheta
      (fun i : Fin (p.natDegree+1) => p.coeff i) hΘ
    rw [majority_iff_order _ _ (by linarith) (by linarith)]
    constructor <;> intro h' <;> linarith
  exact ⟨fun H p hp => (h p).mp (H p hp), fun H p hp => (h p).mpr (H p hp)⟩

private theorem appell_linear (c x t : ℝ) : appellImage ![-c, 1] x t = x*t-c := by
  norm_num [appellImage, Fin.sum_univ_two]
  ring

/-- The linear Schur residual with c = m₂/m₁ has opposite axial amplitudes
at one reflection input. The entries are squared only in the energy readout. -/
theorem first_residual_signed_seed {c : ℝ} (hc : 0 < c) :
    let u := appellImage ![-c, 1] (2*c) (3/4)
    let v := appellImage ![-c, 1] (2*c) (1-3/4)
    signedSeed ((u+v)/2) ((u-v)/2) 1 1 < 0 ∧
      0 < signedSeed ((u+v)/2) ((u-v)/2) 1 2 := by
  dsimp only
  simp_rw [appell_linear]
  norm_num [signedSeed, axialScore, triangleSigns]
  constructor <;> linarith

#print axioms Wells.FullFlowerTheta.flowerSquares_eq
#print axioms Wells.FullFlowerTheta.fullFlowerReadings_eq
#print axioms Wells.FullFlowerTheta.fullFlower_reflection
#print axioms Wells.FullFlowerTheta.xi_fullFlower_integrated_eq
#print axioms Wells.FullFlowerTheta.xi_fullFlower_recovers_theta_energies
#print axioms Wells.FullFlowerTheta.xi_fullFlower_difference_spectrum
#print axioms Wells.FullFlowerTheta.xi_fullFlower_majority_iff
#print axioms Wells.FullFlowerTheta.xi_all_fullFlower_majority_iff_RH
#print axioms Wells.FullFlowerTheta.first_residual_signed_seed

end Wells.FullFlowerTheta
