module

public import Mathlib
public import Theorem6_ThetaSpectrum

@[expose] public section

/-! The actual theta heat trace is the inverse Laplace kernel of the normalized xi product. -/

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Wells.ThetaKernel

open Current Product ThetaSpectrum XiHadamard

private def coefficient (p : Upper) : ℂ := (divisorRate p)⁻¹

private theorem coefficient_summable (hprod : ClassicalXiProduct) :
    Summable (fun p : Upper => (multiplicity p.1 : ℝ) * ‖coefficient p‖) := by
  have h := hprod.1.subtype {p : Zero | 0 < p.1.im}
  change Summable (fun p : Upper => (multiplicity p.1 : ℝ) / ‖p.1.1‖^2) at h
  simpa only [coefficient, divisorRate, norm_inv, norm_neg, norm_pow, div_eq_mul_inv] using h

private theorem centeredXi_quadraticProduct (hprod : ClassicalXiProduct) (z : ℂ) :
    centeredXi z = centeredXi 0 * quadraticProduct coefficient (fun p => multiplicity p.1) z := by
  have hn (p : Zero) : p.1.im ≠ 0 := by
    intro hi
    have he : (p.1.re : ℂ) = p.1 := Complex.ext rfl (by simpa using hi.symm)
    exact XiReflection.centeredXi_real_ne_zero p.1.re (by rw [he]; exact p.2)
  rw [xi_paired_product_without_confinement hprod hn, quadraticProduct]
  congr 1
  congr 1
  funext p
  simp only [coefficient, divisorRate, inv_neg, div_eq_mul_inv, mul_pow, inv_pow, mul_neg,
    sub_eq_add_neg]

private theorem shiftedRate_ne_zero (p : Upper) (q : ℝ) :
    divisorRate p + (q:ℂ)^2 ≠ 0 := by
  intro hz
  have h := congrArg Complex.re hz
  rw [add_re, zero_re, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  nlinarith [(divisorRate_bounds p).1, sq_nonneg q]

private theorem divisorRate_ne_zero (p : Upper) : divisorRate p ≠ 0 := by
  simpa using shiftedRate_ne_zero p 0

private theorem factor_logderiv (p : Upper) (q : ℝ) :
    logDeriv (fun z : ℂ => 1 + z^2 * coefficient p) (q:ℂ) =
      2*(q:ℂ) / (divisorRate p + (q:ℂ)^2) := by
  have hd : HasDerivAt (fun z : ℂ => 1+z^2 * coefficient p) (2*(q:ℂ)*coefficient p) (q:ℂ) := by
    simpa using (((hasDerivAt_id (q:ℂ)).pow 2).mul_const (coefficient p)).const_add 1
  change deriv (fun z : ℂ => 1+z^2 * coefficient p) (q:ℂ) / (1+(q:ℂ)^2*coefficient p) = _
  rw [hd.deriv, coefficient]
  field_simp [divisorRate_ne_zero p, shiftedRate_ne_zero p q]

private theorem factor_ne_zero (p : Upper) (q : ℝ) : 1+(q:ℂ)^2 * coefficient p ≠ 0 := by
  have hr := divisorRate_ne_zero p
  change 1+(q:ℂ)^2 * (divisorRate p)⁻¹ ≠ 0
  rw [← div_eq_mul_inv, add_div' _ _ _ hr, one_mul]
  exact div_ne_zero (shiftedRate_ne_zero p q) hr

private theorem xi_logarithmic_derivative_sum (hprod : ClassicalXiProduct) (q : ℝ) :
    HasSum (fun p : Upper => (multiplicity p.1 : ℂ) * (2*(q:ℂ) / (divisorRate p + (q:ℂ)^2)))
      (logDeriv centeredXi (q:ℂ)) := by
  classical
  let m := fun p : Upper => multiplicity p.1
  let P := quadraticProduct coefficient m
  have hfac (z : ℂ) : centeredXi z = centeredXi 0 * P z := centeredXi_quadraticProduct hprod z
  have hP : P (q:ℂ) ≠ 0 := fun h =>
    XiReflection.centeredXi_real_ne_zero q (by rw [hfac, h, mul_zero])
  have hl := locally_uniform_quadratic_product coefficient m (coefficient_summable hprod)
  have hd (p : Upper) : Differentiable ℂ (fun z : ℂ => 1 + z^2 * coefficient p) := by fun_prop
  have hpointwise (s : Finset Upper) : quadraticPartial coefficient m s =
      ∏ i ∈ s, (fun z : ℂ => 1 + z^2 * coefficient i) ^ m i := by
    funext z
    simp only [quadraticPartial, Finset.prod_apply, Pi.pow_apply]
  have hdiff : ∀ᶠ s in (atTop : Filter (Finset Upper)), DifferentiableOn ℂ
      (quadraticPartial coefficient m s) univ := Eventually.of_forall fun s => by
    rw [hpointwise]
    exact (Differentiable.finsetProd fun i _ => (hd i).pow (m i)).differentiableOn
  have hquo := ((hl.deriv hdiff isOpen_univ).tendsto_at (mem_univ (q:ℂ))).div
    (hl.tendsto_at (mem_univ (q:ℂ))) hP
  have hsum : HasSum (fun p : Upper => (multiplicity p.1 : ℂ) *
      (2*(q:ℂ) / (divisorRate p + (q:ℂ)^2))) (logDeriv P (q:ℂ)) := by
    apply hquo.congr'
    filter_upwards with s
    change logDeriv (quadraticPartial coefficient m s) (q:ℂ) = _
    rw [hpointwise, logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro i _
      change logDeriv (fun z : ℂ => (1 + z^2 * coefficient i) ^ m i) (q:ℂ) = _
      rw [logDeriv_fun_pow (hd i _), factor_logderiv i q]
    · exact fun i _ => pow_ne_zero _ (factor_ne_zero i q)
    · exact fun i _ => ((hd i).pow (m i)).differentiableAt
  have hlog : logDeriv centeredXi (q:ℂ) = logDeriv P (q:ℂ) := by
    conv_lhs => rw [funext hfac]
    exact logDeriv_const_mul _ _ (XiReflection.centeredXi_real_ne_zero 0)
  rw [hlog]
  exact hsum

/-- At s = q² > 0, the Laplace transform is H′(s)/H(s) for H(s) = ξ(½+√s)/ξ(½).
The Hadamard input is independent of the location of the nontrivial zeros. -/
theorem xiTheta_is_canonical_kernel (hprod : ClassicalXiProduct) {q : ℝ} (hq : 0 < q) :
    (∫ x in Ioi 0, Real.exp (-(q^2*x)) * xiTheta x) =
      (logDeriv centeredXi (q:ℂ) / (2*(q:ℂ))).re := by
  rw [xiTheta_laplace_transform hprod.1 (sq_nonneg q)]
  have hq0 : (2:ℂ)*(q:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hq.ne')
  have h := Complex.hasSum_re ((xi_logarithmic_derivative_sum hprod q).div_const (2*(q:ℂ)))
  convert h.tsum_eq using 1
  congr 1
  funext p
  have he : (multiplicity p.1 : ℂ) * (2*(q:ℂ) / (divisorRate p+(q:ℂ)^2)) / (2*(q:ℂ)) =
      (multiplicity p.1 : ℂ) * (divisorRate p+(q:ℂ)^2)⁻¹ := by
     have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
     field_simp [hq0, hq', shiftedRate_ne_zero p q] <;> ring
  rw [he, ← Complex.ofReal_pow, ← Complex.re_ofReal_mul]
  norm_cast

#print axioms Wells.ThetaKernel.xiTheta_is_canonical_kernel

end Wells.ThetaKernel
