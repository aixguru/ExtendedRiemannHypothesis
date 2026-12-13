module

public import Mathlib

@[expose] public section

/-! # The paired product and its logarithmic derivative
Formalization of equations (32)–(33) in Royce Nathan Wells's Essential manuscript.
The classical genus-one factorization input is stated explicitly below.
-/

open Complex Filter Set
open scoped Topology BigOperators

noncomputable section
namespace Wells.Product

def factor (γ : ℝ) (z : ℂ) := 1 + z^2 / (γ : ℂ)^2

def partialProd {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (s : Finset ι) (z : ℂ) :=
  ∏ i ∈ s, factor (γ i) z ^ m i

def pairedProd {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (z : ℂ) :=
  ∏' i, factor (γ i) z ^ m i

/-- Summability counted once for each occurrence is exactly the multiplicity-weighted sum. -/
private theorem summable_occurrences {ι : Type*} (a : ι → ℂ) (m : ι → ℕ)
    (hs : Summable fun i => (m i : ℝ) * ‖a i‖) :
    Summable (fun j : (i : ι) × Fin (m i) => ‖a j.1‖) := by
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
  exact ⟨fun _ => (hasSum_fintype _).summable, by simpa [tsum_fintype, div_eq_mul_inv] using hs⟩

def quadraticPartial {ι : Type*} (a : ι → ℂ) (m : ι → ℕ) (s : Finset ι) (z : ℂ) : ℂ :=
  ∏ i ∈ s, (1 + z^2 * a i)^m i

def quadraticProduct {ι : Type*} (a : ι → ℂ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∏' i, (1 + z^2 * a i)^m i

/-- On compact sets, use the supremum norm to majorize every repeated occurrence. -/
theorem locally_uniform_quadratic_product {ι : Type*} (a : ι → ℂ) (m : ι → ℕ)
    (hs : Summable fun i => (m i : ℝ) * ‖a i‖) :
    TendstoLocallyUniformlyOn (quadraticPartial a m) (quadraticProduct a m) atTop univ := by
  classical
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [TendstoUniformlyOn]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  let Z : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let u (i : ι) : C(K, ℂ) := ⟨fun z => (z : ℂ)^2 * a i, by fun_prop⟩
  have hnorm : Summable (fun j : (i : ι) × Fin (m i) => ‖u j.1‖) := by
    apply ((summable_occurrences a m hs).mul_left (‖Z‖^2)).of_norm_bounded
    intro j
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    apply ((u j.1).norm_le (C := ‖Z‖^2 * ‖a j.1‖) (by positivity)).mpr
    intro z
    dsimp only [u, ContinuousMap.coe_mk]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (Z.norm_coe_le_norm z) 2)
      (norm_nonneg _)
  obtain ⟨P, hp⟩ := multipliable_one_add_of_summable hnorm
  have hp' : HasProd (fun i => (1 + u i)^m i) P := hp.sigma fun i => by
    simpa using (hasProd_fintype (fun _ : Fin (m i) => 1 + u i))
  have hval (z : K) : P z = quadraticProduct a m z := by
    simpa [quadraticProduct, u] using (ContinuousMap.hasProd_apply hp' z).tprod_eq.symm
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hp'
  apply (Metric.tendstoUniformly_iff).mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with s hsε z
  simpa [quadraticPartial, ContinuousMap.prod_apply, hval, u] using hsε z

theorem locally_uniform_product {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (hs : Summable fun i => (m i : ℝ) / (γ i)^2) :
    TendstoLocallyUniformlyOn (partialProd γ m) (pairedProd γ m) atTop univ := by
  have ha : Summable (fun i => (m i : ℝ) * ‖((γ i : ℂ)^2)⁻¹‖) := by
    simpa only [norm_inv, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv] using hs
  have hpartial : partialProd γ m = quadraticPartial (fun i => ((γ i : ℂ)^2)⁻¹) m := by
    funext s z
    simp only [quadraticPartial, partialProd, factor, div_eq_mul_inv]
  have hpaired : pairedProd γ m = quadraticProduct (fun i => ((γ i : ℂ)^2)⁻¹) m := by
    funext z
    simp only [quadraticProduct, pairedProd, factor, div_eq_mul_inv]
  rw [hpartial, hpaired]
  exact locally_uniform_quadratic_product (fun i => ((γ i : ℂ)^2)⁻¹) m ha

private theorem root_ne (q : ℂ) (hq : 0 < q.re) (γ : ℝ) :
    q - (γ : ℂ) * I ≠ 0 ∧ q + (γ : ℂ) * I ≠ 0 := by
  constructor <;> intro h <;> have H := congrArg re h <;> simp at H <;> linarith

private theorem factor_split (γ : ℝ) (hg : γ ≠ 0) (q : ℂ) :
    factor γ q = (q - (γ : ℂ) * I) * (q + (γ : ℂ) * I) / (γ : ℂ)^2 := by
  unfold factor
  have hγ : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg
  field_simp
  linear_combination (γ : ℂ)^2 * I_sq

private theorem factor_diff (γ : ℝ) : Differentiable ℂ (factor γ) := by
  unfold factor
  fun_prop

private theorem partialProd_eq_prod {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (s : Finset ι) : partialProd γ m s = ∏ i ∈ s, factor (γ i) ^ m i := by
  funext z
  simp only [partialProd, Finset.prod_apply, Pi.pow_apply]

private theorem partialProd_diff {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (s : Finset ι) : DifferentiableOn ℂ (partialProd γ m s) univ := by
  rw [partialProd_eq_prod]
  exact (Differentiable.finsetProd fun i _ => (factor_diff (γ i)).pow (m i)).differentiableOn

private theorem factor_logderiv (q : ℂ) (hq : 0 < q.re) (γ : ℝ) (hg : γ ≠ 0) :
    logDeriv (factor γ) q = 1 / (q - (γ : ℂ)*I) + 1 / (q + (γ : ℂ)*I) := by
  let a : ℂ := (γ : ℂ)*I
  have hr := root_ne q hq γ
  have hn : (γ : ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hg)
  have he : factor γ = fun z => ((z-a)*(z+a)) * ((γ : ℂ)^2)⁻¹ := by
    funext z
    rw [factor_split γ hg, div_eq_mul_inv]
  rw [he, logDeriv_mul_const _ _ (inv_ne_zero hn)]
  change logDeriv ((fun z : ℂ => z-a) * fun z : ℂ => z+a) q = _
  rw [logDeriv_mul (f := fun z => z-a) (g := fun z => z+a) q hr.1 hr.2
    (by fun_prop) (by fun_prop)]
  simp [logDeriv_apply, a]

/-- Real part of the two simple poles, with the ordinate sign retained in each denominator. -/
private theorem real_pair (q : ℂ) (γ : ℝ) :
    (1 / (q - (γ : ℂ)*I) + 1 / (q + (γ : ℂ)*I)).re =
      q.re / (q.re^2 + (q.im-γ)^2) + q.re / (q.re^2 + (q.im+γ)^2) := by
  simp [div_re, normSq_apply, pow_two]

/-- Equation (33) from (32). Local uniform convergence of the products and convergence
of their derivatives are proved here from the inverse-square zero sum. -/
theorem equation_33_of_32 {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (hg : ∀ i, 0 < γ i) (hs : Summable fun i => (m i : ℝ) / (γ i)^2)
    (F : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (h32 : ∀ z, F z = c * pairedProd γ m z)
    (q : ℂ) (hq : 0 < q.re) (hF : F q ≠ 0) :
    HasSum (fun i => (m i : ℝ) *
      (q.re / (q.re^2 + (q.im-γ i)^2) + q.re / (q.re^2 + (q.im+γ i)^2)))
      (deriv F q / F q).re := by
  classical
  have hP : pairedProd γ m q ≠ 0 := fun h => hF (by rw [h32, h, mul_zero])
  have hloc := locally_uniform_product γ m hs
  have hd : ∀ᶠ s in (atTop : Filter (Finset ι)), DifferentiableOn ℂ (partialProd γ m s) univ :=
    Eventually.of_forall (partialProd_diff γ m)
  have hder := (hloc.deriv hd isOpen_univ).tendsto_at (mem_univ q)
  have hquot := hder.div (hloc.tendsto_at (mem_univ q)) hP
  have hsum : HasSum (fun i => (m i : ℂ) *
      (1/(q - (γ i : ℂ)*I) + 1/(q + (γ i : ℂ)*I))) (logDeriv (pairedProd γ m) q) := by
    apply hquot.congr'
    filter_upwards with s
    change logDeriv (partialProd γ m s) q = _
    rw [partialProd_eq_prod, logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro i _
      change logDeriv (fun z => factor (γ i) z ^ m i) q = _
      rw [logDeriv_fun_pow (factor_diff _ q), factor_logderiv q hq _ (hg i).ne']
    · intro i _
      change factor (γ i) q ^ m i ≠ 0
      rw [factor_split _ (hg i).ne']
      exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (root_ne q hq _).1 (root_ne q hq _).2)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (hg i).ne')))
    · exact fun i _ => (factor_diff _ q).pow _
  have hf : logDeriv F q = logDeriv (pairedProd γ m) q := by
    rw [funext h32, logDeriv_const_mul _ _ hc]
  change HasSum _ (logDeriv F q).re
  rw [hf]
  convert Complex.hasSum_re hsum using 1
  funext i
  rw [← real_pair, ← re_ofReal_mul]
  norm_cast

/-- The elementary factor used in the classical order-one Hadamard product. -/
def genusOne (w : ℂ) := (1 - w) * exp w

theorem cancel_exponentials (w : ℂ) :
    genusOne w * genusOne (-w) = 1 - w^2 := by
  unfold genusOne
  rw [show (1-w)*exp w*((1- -w)*exp (-w)) =
      ((1-w)*(1+w))*(exp w * exp (-w)) by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring

private theorem on_axis_factor (q : ℂ) (γ : ℝ) (hg : γ ≠ 0) :
    1 - (q / ((γ : ℂ)*I))^2 = factor γ q := by
  unfold factor
  rw [div_pow, mul_pow, I_sq]
  have hγ := ofReal_ne_zero.mpr hg
  field_simp
  ring

private theorem paired_even {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (z : ℂ) :
    pairedProd γ m (-z) = pairedProd γ m z := by simp [pairedProd, factor]

private theorem deriv_even_zero (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0)
    (he : ∀ z, f (-z) = f z) : deriv f 0 = 0 := by
  have H : HasDerivAt (fun z : ℂ => f (-z)) (deriv f 0 * (-1)) 0 := by
    have h := (show HasDerivAt f (deriv f 0) (-(0 : ℂ)) by simpa using hf.hasDerivAt).comp 0
      (hasDerivAt_id 0).neg
    change HasDerivAt (fun z : ℂ => f (-z)) _ 0 at h
    simpa using h
  rw [funext he] at H
  have h := H.unique hf.hasDerivAt
  linear_combination -h / 2

/-- Standard Hadamard data before imposing RH. The two Bool indices run over the
distinct zeros ρ and -ρ of each pair, with multiplicity m. The general exponential
prefactor is c exp(bz). This is a hypothesis about the product, with no current or
logarithmic derivative in its statement. -/
structure HadamardData (F : ℂ → ℂ) (ι : Type*) where
  root : ι → ℂ
  mult : ι → ℕ
  mult_pos : ∀ i, 0 < mult i
  upper : ∀ i, 0 < (root i).im
  is_root : ∀ i, F (root i) = 0
  inverse_sq : Summable (fun i => (mult i : ℝ) / ‖root i‖^2)
  c : ℂ
  c_ne : c ≠ 0
  slope : ℂ
  expansion : ∀ z, HasProd (fun j : ι × Bool =>
    genusOne (if j.2 then -(z / root j.1) else z / root j.1) ^ mult j.1)
    (F z / (c * exp (slope*z)))

private theorem axial_root {ι : Type*} {F : ℂ → ℂ} (H : HadamardData F ι)
    (hline : ∀ q, F q = 0 → q.re = 0) (i : ι) :
    H.root i = ((H.root i).im : ℂ)*I := by
  apply Complex.ext <;> simp [hline _ (H.is_root i)]

private theorem axial_sum {ι : Type*} {F : ℂ → ℂ} (H : HadamardData F ι)
    (hline : ∀ q, F q = 0 → q.re = 0) :
    Summable (fun i => (H.mult i : ℝ) / (H.root i).im ^ 2) := by
  have he (i : ι) : ‖H.root i‖ = (H.root i).im := by
    conv_lhs => rw [axial_root H hline i]
    simp [abs_of_pos (H.upper i)]
  simpa only [he] using H.inverse_sq

/-- Equation (32), including removal of the possible exponential slope using evenness.
The input is the ordinary genus-one Hadamard product indexed by signed zero pairs. -/
theorem equation_32 {ι : Type*} {F : ℂ → ℂ} (H : HadamardData F ι)
    (hline : ∀ q, F q = 0 → q.re = 0) (he : ∀ q, F (-q) = F q) :
    ∀ q, F q = F 0 * pairedProd (fun i => (H.root i).im) H.mult q := by
  let γ := fun i => (H.root i).im
  let P := pairedProd γ H.mult
  have P0 : P 0 = 1 := by simp [P, pairedProd, factor]
  have hfactor (z : ℂ) : F z = H.c * exp (H.slope*z) * P z := by
    have hpair : HasProd (fun i => factor (γ i) z ^ H.mult i)
        (F z / (H.c * exp (H.slope*z))) := (H.expansion z).prod_fiberwise fun i => by
      convert hasProd_fintype (fun k : Bool =>
        genusOne (if k then -(z / H.root i) else z / H.root i) ^ H.mult i) using 1
      simp only [Fintype.prod_bool, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_pow, mul_comm (genusOne _), cancel_exponentials, axial_root H hline i]
      exact congrArg (fun w : ℂ => w ^ H.mult i) (on_axis_factor z _ (H.upper i).ne').symm
    have ht : P z = F z / (H.c * exp (H.slope*z)) := hpair.tprod_eq
    have := (eq_div_iff (mul_ne_zero H.c_ne (Complex.exp_ne_zero _))).mp ht
    exact this.symm.trans (mul_comm _ _)
  have hc : F 0 = H.c := by simpa [P0] using hfactor 0
  have L := locally_uniform_product γ H.mult (axial_sum H hline)
  have hds : ∀ᶠ s in (atTop : Filter (Finset ι)), DifferentiableOn ℂ
      (partialProd γ H.mult s) univ := Eventually.of_forall (partialProd_diff γ H.mult)
  have hdp : DifferentiableAt ℂ P 0 :=
    (L.differentiableOn hds isOpen_univ).differentiableAt (by simp)
  have hpder : HasDerivAt P 0 0 :=
    by simpa only [deriv_even_zero P hdp (paired_even γ H.mult)] using hdp.hasDerivAt
  have hexp : HasDerivAt (fun z : ℂ => exp (H.slope*z)) H.slope 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul H.slope).cexp
  have hd : HasDerivAt F (H.c * H.slope) 0 := by
    have hprod : HasDerivAt (fun z => H.c * exp (H.slope*z) * P z) (H.c * H.slope) 0 := by
      have hmul := (hexp.const_mul H.c).mul hpder
      change HasDerivAt (fun z => H.c * exp (H.slope*z) * P z) _ 0 at hmul
      simpa [P0] using hmul
    exact hprod.congr_of_eventuallyEq (Eventually.of_forall hfactor)
  have hb : H.slope = 0 := (mul_eq_zero.mp
    (hd.deriv.symm.trans (deriv_even_zero F hd.differentiableAt he))).resolve_left H.c_ne
  intro q
  simpa [hb, hc, P] using hfactor q

end Wells.Product
end

#print axioms Wells.Product.locally_uniform_product
#print axioms Wells.Product.locally_uniform_quadratic_product
#print axioms Wells.Product.equation_32
#print axioms Wells.Product.equation_33_of_32
