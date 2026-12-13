module

public import Mathlib
public import Theorem6_ThetaResidualCriterion
public import Theorem6_FiveD4_NumberFields

@[expose] public section

/-!
# Proofs of the contribution criteria

The ordinary statements concern Mathlib's `RiemannHypothesis`. They use the
completed xi function centered at one half. The first formalizes the positive
current criterion of Theorem 6 assuming the classical xi Hadamard product.
The second uses the actual xi zero-divisor heat trace and concerns every
nonzero polynomial with real coefficients. Its summability and infinitude
inputs are stated explicitly. The number-field statement uses a continuation
of the ideal-norm Dirichlet series and takes both rates along the same path.
-/

open Complex MeasureTheory Polynomial Set
open scoped BigOperators Nat NumberField

noncomputable section
namespace Wells.Submission

def xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def centeredXi (q : ℂ) : ℂ := xi (1 / 2 + q)

abbrev Zero := {q : ℂ // centeredXi q = 0}

abbrev Upper := {q : Zero // 0 < q.1.im}

def multiplicity (q : Zero) : ℕ := analyticOrderNatAt centeredXi q.1

def genusOne (w : ℂ) : ℂ := (1 - w) * exp w

/-- The unpaired Hadamard product before any hypothesis on zero locations. -/
def ClassicalXiProduct : Prop :=
  (Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2)) ∧
  ∃ b : ℂ, ∀ z : ℂ, HasProd (fun p : Zero => genusOne (z / p.1) ^ multiplicity p)
    (centeredXi z / (centeredXi 0 * exp (b*z)))

def current (F : ℂ → ℂ) (q : ℂ) : ℝ :=
  normSq (F q + deriv F q) - normSq (F q - deriv F q)

abbrev Axis := Fin 5

def containingSections (axes : Finset Axis) : Finset Axis := Finset.univ \ axes

def restrictToSection (v : Axis → ℝ) (k : Axis) (i : Axis) : ℝ := if i = k then 0 else v i

def rootAxes : Finset Axis := {0, 4}

def signedRootSection (v : Axis → ℝ) (k : Axis) : ℝ × ℝ :=
  let u := restrictToSection v k
  if k ∈ containingSections rootAxes then (u 0 + u 4, u 0 - u 4) else 0

def assembleSignedRoots (v : Axis → ℝ) : ℝ × ℝ :=
  (1 / 3 : ℝ) • ∑ k : Axis, signedRootSection v k

def appellImage {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin N, c i * ((x*t)^i.val / (i.val !:ℝ))

def appellCoordinates {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) : Axis → ℝ :=
  ![appellImage c x t, 0, 0, 0, appellImage c x (1-t)]

def rootEnergies (r : ℝ × ℝ) : ℝ × ℝ := ((r.1 / 2)^2, (r.2 / 2)^2)

def assembledEnergies (v : Axis → ℝ) : ℝ × ℝ :=
  (1/3 : ℝ) • ∑ k : Axis, rootEnergies (signedRootSection v k)

def heatTrace {ι : Type*} (w : ι → ℝ) (r : ι → ℂ) (x : ℝ) : ℝ :=
  ∑' i, w i * (exp (-r i * x)).re

def divisorRate (p : Upper) : ℂ := -(p.1.1^2)

def divisorWeight (p : Upper) : ℝ := multiplicity p.1

def xiTheta : ℝ → ℝ := heatTrace divisorWeight divisorRate

def weightedEnergiesAt {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) (x : ℝ) : ℝ × ℝ :=
  let e (t : ℝ) := assembledEnergies (appellCoordinates c x t)
  (Θ x * (x * ∫ t in (0:ℝ)..1, (e t).1), Θ x * (x * ∫ t in (0:ℝ)..1, (e t).2))

def integratedEnergies {N : ℕ} (Θ : ℝ → ℝ) (c : Fin N → ℝ) : ℝ × ℝ :=
  (∫ x in Ioi 0, (weightedEnergiesAt Θ c x).1, ∫ x in Ioi 0, (weightedEnergiesAt Θ c x).2)

def xiResidualEnergies (p : ℝ[X]) : ℝ × ℝ :=
  integratedEnergies xiTheta (fun i : Fin (p.natDegree+1) => p.coeff i)

abbrev Space := EuclideanSpace ℝ (Fin 3)

def vec (a b c : ℝ) : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a,b,c]

def chart (w : ℂ) : Space :=
  vec ((normSq w-1)/(1+normSq w)) (2*w.im/(1+normSq w)) (2*w.re/(1+normSq w))

def stateOf (f g : ℂ) : Space :=
  if g=0 ∧ f≠0 then vec 1 0 0 else chart (f/g)

def center (s : ℂ) : ℂ := s - 1/2

def direction (p : ℂ) : ℂ := if p = 0 then I else p / (‖p‖ : ℂ)

def coordinates (Z : ℂ → ℂ) (u : ℂ) : Axis → ℝ :=
  let P := stateOf (Z u) (deriv Z u)
  ![P 1, P 0, 0, 0, P 2]

def readings (Z : ℂ → ℂ) (s : ℂ) (t : ℝ) : ℝ × ℝ :=
  assembleSignedRoots (coordinates Z (s + (t : ℂ) * direction (center s)))

def rates (Z : ℂ → ℂ) (s : ℂ) : ℝ × ℝ := deriv (readings Z s) 0

abbrev NonzeroIdeal (K : Type*) [Field K] [NumberField K] := {I : Ideal (𝓞 K) // I ≠ ⊥}

def idealTerm (K : Type*) [Field K] [NumberField K] (I : NonzeroIdeal K) (s : ℂ) : ℂ :=
  (Ideal.absNorm I.1 : ℂ) ^ (-s)

def IsContinuation (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun I : NonzeroIdeal K => idealTerm K I s) (Z s)

def StripZero (Z : ℂ → ℂ) (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1 ∧ Z s = 0

/-- The ordinary contribution current is strictly positive right of the central line iff RH. -/
theorem positive_current_iff_RH (hprod : ClassicalXiProduct) :
    (∀ q : ℂ, 0 < q.re → 0 < current centeredXi q) ↔ RiemannHypothesis := by
  exact (Wells.XiHadamard.xi_RH_iff_positive_current hprod).symm

/-- Strict dominance after full theta integration is equivalent to RH. -/
theorem all_residual_strict_order_iff_RH [Infinite Upper]
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2)) :
    (∀ p : ℝ[X], p ≠ 0 → (xiResidualEnergies p).2 < (xiResidualEnergies p).1) ↔ RiemannHypothesis := by
  letI : Infinite Wells.XiHadamard.Upper := by
    change Infinite Upper
    infer_instance
  exact Wells.ThetaResidualCriterion.all_residual_strict_order_iff_RH hsum

/-- The equal-rate criterion for the extended Riemann hypothesis of a number field. -/
theorem field_rates_iff_critical_line (K : Type*) [Field K] [NumberField K]
    (Z : ℂ → ℂ) (hZ : IsContinuation K Z) :
    (∀ s : ℂ, StripZero Z s → (rates Z s).1 = (rates Z s).2) ↔
      (∀ s : ℂ, StripZero Z s → s.re = 1/2) := by
  exact Wells.FiveD4NumberFields.rate_criterion_iff K ⟨hZ.1, hZ.2⟩

end Wells.Submission
