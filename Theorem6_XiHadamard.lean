module

public import Mathlib
public import Theorem6_Product
public import Theorem6_Current

@[expose] public section

/-! # Applying (32)–(33) to the actual zero divisor of the centered Riemann xi function

The input `ClassicalXiProduct` is the ordinary, unpaired, genus-one factorization
and its inverse-square summability bound. The ordinates and their multiplicities
below are obtained from the function itself.
-/

open Complex Filter Set
open scoped Topology BigOperators
open Wells.Current Wells.Product

noncomputable section
namespace Wells.XiHadamard

abbrev Zero := {z : ℂ // centeredXi z = 0}
abbrev Upper := {p : Zero // 0 < p.1.im}

private theorem evenXi (z : ℂ) : centeredXi (-z) = centeredXi z := by
  unfold centeredXi xi
  rw [show (1/2 : ℂ) + -z = 1 - (1/2 + z) by ring, completedRiemannZeta₀_one_sub]
  ring

private theorem entireXi : AnalyticOnNhd ℂ centeredXi univ := by
  have hd : Differentiable ℂ xi := by
    unfold xi
    exact ((differentiable_const (1 : ℂ)).add ((differentiable_id.mul
      (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)).div_const 2
  exact fun q _ => (hd.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)).analyticAt q

def multiplicity (p : Zero) : ℕ := analyticOrderNatAt centeredXi p.1

theorem local_factor (p : Zero) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p.1 ∧ g p.1 ≠ 0 ∧
      ∀ᶠ z in 𝓝 p.1, centeredXi z = (z-p.1)^(multiplicity p) • g z := by
  apply (entireXi p.1 (mem_univ _)).analyticOrderAt_ne_top.mp
  intro h
  have hzero := analyticOrderAt_eq_top.mp h
  have hall := entireXi.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) hzero (mem_univ (1/2 : ℂ))
  norm_num [centeredXi, xi] at hall

theorem mult_pos (p : Zero) : 0 < multiplicity p := by
  obtain ⟨g, _, hne, heq⟩ := local_factor p
  by_contra! h
  have hz : multiplicity p = 0 := Nat.eq_zero_of_le_zero h
  exact hne (by simpa [p.2, hz] using heq.self_of_nhds.symm)

private def opposite (p : Zero) : Zero := ⟨-p.1, (evenXi _).trans p.2⟩

private theorem opposite_mult (p : Zero) : multiplicity (opposite p) = multiplicity p := by
  apply AnalyticAt.unique_eventuallyEq_pow_smul_nonzero (local_factor (opposite p))
  obtain ⟨g, ha, hn, hfactor⟩ := local_factor p
  let n := multiplicity p
  let G := fun z : ℂ => (-1 : ℂ)^n * g (-z)
  refine ⟨G, ?_, ?_, ?_⟩
  · have hag : AnalyticAt ℂ g (-((opposite p).1)) := by simpa [opposite] using ha
    exact analyticAt_const.mul (hag.comp analyticAt_id.neg)
  · simpa [G, opposite] using mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) hn
  · have ht : Tendsto (fun z : ℂ => -z) (𝓝 (opposite p).1) (𝓝 p.1) := by
      simpa [opposite] using (continuous_neg.continuousAt (x := -p.1)).tendsto
    filter_upwards [ht.eventually hfactor] with z hz
    rw [← evenXi z, hz]
    change (-z - p.1)^n * g (-z) = (z - -p.1)^n * ((-1 : ℂ)^n * g (-z))
    rw [show -z - p.1 = (z - -p.1)*(-1) by ring, mul_pow, mul_assoc]

/-- Classical Hadamard input, before any use of RH. There is no pairing of
zeros or logarithmic derivative in this proposition. -/
def ClassicalXiProduct : Prop :=
  (Summable (fun p : Zero => (multiplicity p : ℝ) / ‖p.1‖^2)) ∧
  ∃ b : ℂ, ∀ z : ℂ, HasProd (fun p : Zero => genusOne (z / p.1) ^ multiplicity p)
    (centeredXi z / (centeredXi 0 * exp (b*z)))

private theorem nonzero_center {b : ℂ}
    (H : ∀ z : ℂ, HasProd (fun p : Zero => genusOne (z / p.1) ^ multiplicity p)
      (centeredXi z / (centeredXi 0 * exp (b*z)))) : centeredXi 0 ≠ 0 := by
  intro h
  have hp : HasProd (fun _ : Zero => (1 : ℂ)) 0 := by
    simpa only [h, zero_div, genusOne, sub_zero, Complex.exp_zero, mul_one, one_pow] using H 0
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (hasProd_one.unique hp)

private def signedRoot (p : Upper × Bool) : Zero :=
  if p.2 then opposite p.1.1 else p.1.1

private def signedEquiv (hne : ∀ p : Zero, p.1.im ≠ 0) : Upper × Bool ≃ Zero where
  toFun := signedRoot
  invFun p := if h : 0 < p.1.im then (⟨p, h⟩, false) else
    (⟨opposite p, neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (hne p))⟩, true)
  left_inv := by
    rintro ⟨p, b⟩
    cases b <;> simp [signedRoot, opposite, p.2, not_lt_of_ge p.2.le]
  right_inv := by
    intro p
    by_cases h : 0 < p.1.im <;> simp [signedRoot, h, opposite]

private def fromOrdinaryNoRealZeros (hprod : ClassicalXiProduct) (him : ∀ p : Zero, p.1.im ≠ 0) :
    HadamardData centeredXi Upper := by
  let b := hprod.2.choose
  have hex := hprod.2.choose_spec
  have h0 := nonzero_center hex
  refine { root := fun r => r.1.1, mult := fun r => multiplicity r.1,
           mult_pos := fun r => mult_pos r.1, upper := fun r => r.2,
           is_root := fun r => r.1.2, inverse_sq := hprod.1.subtype _,
           c := centeredXi 0, c_ne := h0, slope := b, expansion := ?_ }
  intro z
  apply ((signedEquiv him).hasProd_iff.mpr (hex z)).congr_fun
  rintro ⟨p, k⟩
  cases k
  · rfl
  · change genusOne (-(z / p.1.1)) ^ multiplicity p.1 =
      genusOne (z / (-p.1.1)) ^ multiplicity (opposite p.1)
    rw [opposite_mult, div_neg]

private def fromOrdinary (hprod : ClassicalXiProduct) (hRH : RiemannHypothesis) :
    HadamardData centeredXi Upper :=
  fromOrdinaryNoRealZeros hprod fun p hi => by
    have hre := xi_confinement_iff_RH.mpr hRH p.1 p.2
    have hp : p.1 = 0 := Complex.ext (by simpa using hre) (by simpa using hi)
    exact nonzero_center hprod.2.choose_spec ((congrArg centeredXi hp).symm.trans p.2)

/-- Pair opposite zeros before making any assumption of critical-line confinement. -/
theorem xi_paired_product_without_confinement (hprod : ClassicalXiProduct)
    (him : ∀ p : Zero, p.1.im ≠ 0) (z : ℂ) :
    centeredXi z = centeredXi 0 * ∏' p : Upper, (1-(z/p.1.1)^2)^multiplicity p.1 := by
  let H := fromOrdinaryNoRealZeros hprod him
  let P (z : ℂ) := ∏' p : Upper, (1-(z/p.1.1)^2)^multiplicity p.1
  have h0 : centeredXi 0 ≠ 0 := H.c_ne
  have hfac (z : ℂ) : centeredXi z = (centeredXi 0 * exp (H.slope*z)) * P z := by
    have hp : HasProd (fun p : Upper => (1-(z/p.1.1)^2)^multiplicity p.1)
        (centeredXi z / (centeredXi 0 * exp (H.slope*z))) := (H.expansion z).prod_fiberwise fun p => by
      convert hasProd_fintype (fun k : Bool =>
         genusOne (if k then -(z/p.1.1) else z/p.1.1)^multiplicity p.1) using 1 <;> try rfl
      simp only [Fintype.prod_bool, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_pow, mul_comm (genusOne _), cancel_exponentials]
    exact ((eq_div_iff (mul_ne_zero h0 (Complex.exp_ne_zero _))).mp hp.tprod_eq).symm.trans
      (mul_comm _ _)
  have heven (z : ℂ) : P (-z) = P z := by simp [P, neg_div]
  have he : (fun z : ℂ => exp (H.slope*z)) =ᶠ[𝓝 0] fun z => exp (-H.slope*z) := by
    have hn : ∀ᶠ z in 𝓝 (0:ℂ), centeredXi z ≠ 0 :=
      (entireXi 0 (mem_univ _)).continuousAt.eventually_ne h0
    filter_upwards [hn] with z hz
    have hP : P z ≠ 0 := fun h => hz (by rw [hfac, h, mul_zero])
    have hneg : centeredXi z = (centeredXi 0 * exp (-H.slope*z)) * P z := by
      simpa only [evenXi, heven, mul_neg, neg_mul] using hfac (-z)
    exact mul_left_cancel₀ h0 (mul_right_cancel₀ hP ((hfac z).symm.trans hneg))
  have hd : HasDerivAt (fun z : ℂ => exp (H.slope*z)) H.slope 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul H.slope).cexp
  have hdneg : HasDerivAt (fun z : ℂ => exp (-H.slope*z)) (-H.slope) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (-H.slope)).cexp
  have hls : H.slope = -H.slope := (hd.congr_of_eventuallyEq he.symm).unique hdneg
  have hb : H.slope = 0 := by linear_combination hls / 2
  simpa [hb, P] using hfac z

/-- Theorem 6, equation (32), indexed by the upper zeros of the actual xi function. -/
theorem xi_equation_32 (hprod : ClassicalXiProduct) (hRH : RiemannHypothesis) (z : ℂ) :
    centeredXi z = centeredXi 0 *
      pairedProd (fun p : Upper => p.1.1.im) (fun p => multiplicity p.1) z :=
  equation_32 (fromOrdinary hprod hRH) (xi_confinement_iff_RH.mpr hRH) evenXi z

/-- Theorem 6, equation (33), with the actual zero ordinates and analytic multiplicities. -/
theorem xi_equation_33 (hprod : ClassicalXiProduct) (hRH : RiemannHypothesis)
    (q : ℂ) (hq : 0 < q.re) :
    HasSum (fun p : Upper => (multiplicity p.1 : ℝ) *
      (q.re / (q.re^2 + (q.im-p.1.1.im)^2) + q.re / (q.re^2 + (q.im+p.1.1.im)^2)))
      (deriv centeredXi q / centeredXi q).re := by
  have line := xi_confinement_iff_RH.mpr hRH
  have hsum : Summable fun p : Upper => (multiplicity p.1 : ℝ) / (p.1.1.im)^2 := by
    have norm_im (p : Upper) : ‖p.1.1‖ = p.1.1.im := by
      have h : p.1.1 = (p.1.1.im : ℂ)*I := by apply Complex.ext <;> simp [line _ p.1.2]
      conv_lhs => rw [h]
      simp [abs_of_pos p.2]
    simpa only [norm_im] using
      (show Summable (fun p : Upper => (multiplicity p.1 : ℝ) / ‖p.1.1‖^2) from
        hprod.1.subtype _)
  exact equation_33_of_32 _ _ (fun p : Upper => p.2) hsum _ _ (nonzero_center hprod.2.choose_spec)
    (xi_equation_32 hprod hRH) q hq (fun h => hq.ne' (line _ h))

theorem xi_two : xi 2 = (Real.pi : ℂ) / 6 := by
  rw [xi_eq_completed (by norm_num) (by norm_num)]
  have hz := riemannZeta_def_of_ne_zero (s := 2) (by norm_num)
  rw [riemannZeta_two] at hz
  have hg : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    norm_num [Gammaℝ_def, cpow_neg_one]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl : completedRiemannZeta 2 = (Real.pi : ℂ)/6 := by
    apply mul_right_cancel₀ hp
    calc
      completedRiemannZeta 2 * (Real.pi : ℂ) = (Real.pi : ℂ)^2/6 := by
        simpa [hg] using hz.symm
      _ = _ := by ring
  rw [hl]
  ring

private theorem exists_upper (hprod : ClassicalXiProduct) (hRH : RiemannHypothesis) :
    Nonempty Upper := by
  by_contra! hempty
  letI : IsEmpty Upper := hempty
  have hconst (z : ℂ) : centeredXi z = centeredXi 0 := by
    simpa [pairedProd] using xi_equation_32 hprod hRH z
  have heq := (hconst (3/2)).trans (hconst (1/2)).symm
  unfold centeredXi at heq
  norm_num [xi_two, show xi 1 = 1/2 by norm_num [xi]] at heq
  have h := congrArg Complex.re heq
  norm_num at h
  linarith [Real.pi_gt_three]

/-- With the classical product as the only background input, RH is equivalent to
strict positivity of the manuscript's current on the right half-plane. -/
theorem xi_RH_iff_positive_current (hprod : ClassicalXiProduct) :
    RiemannHypothesis ↔ ∀ q : ℂ, 0 < q.re → 0 < current centeredXi q := by
  constructor
  · intro hRH q hq
    letI : Nonempty Upper := exists_upper hprod hRH
    exact current_pos_of_paired_series _ _ hq
      (fun hz => hq.ne' (xi_confinement_iff_RH.mpr hRH q hz)) _ _
      (fun p : Upper => mult_pos p.1) (xi_equation_33 hprod hRH q hq)
  · intro hp
    exact xi_current_nonneg_implies_RH fun q hq => (hp q hq.1).le

end Wells.XiHadamard
end

#print axioms Wells.XiHadamard.xi_equation_32
#print axioms Wells.XiHadamard.xi_paired_product_without_confinement
#print axioms Wells.XiHadamard.xi_equation_33
#print axioms Wells.XiHadamard.xi_RH_iff_positive_current
