module

public import Mathlib
public import Theorem6_ThetaResidualCriterion

@[expose] public section

/-! # Integrated polynomial-energy criterion for the Riemann Hypothesis

The centered xi zero divisor defines a heat trace and two Appell energies.
The first theorem characterizes RH by strict positivity of their difference.
The second gives an explicit quantitative obstruction from any off-line zero.
Neither theorem asserts RH unconditionally. -/

open Complex MeasureTheory Polynomial Set
open scoped BigOperators Nat

noncomputable section
namespace Wells.Submission

def xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def centeredXi (q : ℂ) : ℂ := xi (1 / 2 + q)

abbrev Zero := {q : ℂ // centeredXi q = 0}

abbrev Upper := {q : Zero // 0 < q.1.im}

def multiplicity (q : Zero) : ℕ := analyticOrderNatAt centeredXi q.1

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

/-- Strict dominance after full theta integration is equivalent to RH. -/
theorem all_residual_strict_order_iff_RH [Infinite Upper]
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2)) :
    (∀ p : ℝ[X], p ≠ 0 → (xiResidualEnergies p).2 < (xiResidualEnergies p).1) ↔ RiemannHypothesis := by
  letI : Infinite Wells.XiHadamard.Upper := by
    change Infinite Upper
    infer_instance
  exact Wells.ThetaResidualCriterion.all_residual_strict_order_iff_RH hsum

/-- An off-line zero yields an explicit geometrically damped polynomial family.
The estimate uses the total squared inverse-rate mass as a conservative tail bound. -/
theorem off_line_zero_quantitative_reversal
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) :
    ∃ (H : ℝ[X]) (B : ℝ), 0 ≤ B ∧ ∀ n : ℕ,
      let a := (divisorRate q)⁻¹
      let D : ℝ[X] := X * (C (2*a.re) - X) * C ((normSq a)⁻¹)
      let p := H * D^n
      p ≠ 0 ∧ (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤
        -divisorWeight q + (B * (9/16:ℝ)^n)^2 *
          (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) := by
  exact Wells.ThetaResidualCriterion.off_line_zero_quantitative_reversal hsum q hq

end Wells.Submission
