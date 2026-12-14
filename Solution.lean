module

public import Mathlib
public import Theorem6_ThetaResidualCriterion

@[expose] public section

/-! # Explicit degree bounds for detecting an off-critical-line xi zero

The reflected Appell energy difference is tested with a polynomial whose
allowed degree is bounded in terms of a specified complete competing-zero
window and a certified upper bound for the squared inverse-rate mass.
These are conditional detection results, not an unconditional RH proof. -/

open Complex MeasureTheory Polynomial Set
open scoped BigOperators Nat ComplexConjugate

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

/-- Explicit separation constant from the supplied finite zero window. -/
def xiWindowConstant (q : Upper) (s : Finset Upper) : ℝ :=
  let b := (divisorRate q)⁻¹
  let a (r : Upper) := (divisorRate r)⁻¹
  let u := I / (b * ∏ r ∈ s, (b-a r)*(b-conj (a r)))
  let k := u.im / b.im
  (4:ℝ)^s.card * (‖u.re-k*b.re‖+‖k‖)

/-- An explicit degree bound at each damping exponent, with all constants
specified by the finite competing-zero window and a certified spectral mass bound. -/
theorem off_line_zero_degree_reversal_bound
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) (s : Finset Upper)
    (hsep : ∀ r ∈ s, (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ ∧
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹))
    (hcover : ∀ r : Upper, ‖(divisorRate q)⁻¹‖/4 ≤ ‖(divisorRate r)⁻¹‖ →
      (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ →
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹) → r ∈ s)
    (T : ℝ) (hT : (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) ≤ T) (n : ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*n ∧
      (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤
        -divisorWeight q + (xiWindowConstant q s * (9/16:ℝ)^n)^2 * T := by
  exact Wells.ThetaResidualCriterion.off_line_zero_degree_reversal_bound hsum q hq s hsep hcover T hT n

/-- A fully specified degree limit with a guaranteed energy reversal of at
least half the target multiplicity. No existential polynomial or tail constant
appears in the degree limit. -/
theorem off_line_zero_explicit_degree_witness
    (hsum : Summable (fun q : Zero => (multiplicity q : ℝ) / ‖q.1‖^2))
    (q : Upper) (hq : q.1.1.re ≠ 0) (s : Finset Upper)
    (hsep : ∀ r ∈ s, (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ ∧
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹))
    (hcover : ∀ r : Upper, ‖(divisorRate q)⁻¹‖/4 ≤ ‖(divisorRate r)⁻¹‖ →
      (divisorRate r)⁻¹ ≠ (divisorRate q)⁻¹ →
      (divisorRate r)⁻¹ ≠ conj ((divisorRate q)⁻¹) → r ∈ s)
    (T : ℝ) (hT : (∑' r : Upper, divisorWeight r * ‖(divisorRate r)⁻¹‖^2) ≤ T) :
    let N := Nat.ceil (2 * (xiWindowConstant q s)^2 * T / divisorWeight q)
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ 2*s.card+1+2*N ∧
      (xiResidualEnergies p).1 - (xiResidualEnergies p).2 ≤ -divisorWeight q / 2 := by
  exact Wells.ThetaResidualCriterion.off_line_zero_explicit_degree_witness hsum q hq s hsep hcover T hT

end Wells.Submission
