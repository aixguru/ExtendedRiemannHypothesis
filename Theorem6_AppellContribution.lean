module

public import Mathlib

@[expose] public section

/-! # The signed Pascal–Beta contribution at all polynomial degrees

The two matrices below are the reflected and unsigned Appell forms of
Sections 104 and 105 of the manuscript. Their common moments are retained
throughout. The linear residual supplies an exact test of pointwise ordering.
-/

open Set MeasureTheory Metric
open scoped Nat Topology

noncomputable section
namespace Wells.AppellContribution

private theorem beta_nat (i j : ℕ) :
    (∫ t : ℝ in (0)..1, t^i * (1-t)^j) = ((i !:ℝ)*(j !:ℝ))/((i+j+1) !:ℝ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < ((i:ℂ)+1).re by simp; positivity)
    (show 0 < ((j:ℂ)+1).re by simp; positivity)
  have hsum : (i:ℂ)+1+((j:ℂ)+1) = ((i+j+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [hsum,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial] at h
  have he : Complex.betaIntegral ((i:ℂ)+1) ((j:ℂ)+1) =
      ((∫ t : ℝ in (0)..1, t^i * (1-t)^j : ℝ):ℂ) := by
    rw [Complex.betaIntegral,← intervalIntegral.integral_ofReal]
    simp only [add_sub_cancel_right,Complex.cpow_natCast,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_one]
  have hr : (i !:ℝ)*(j !:ℝ) = ((i+j+1) !:ℝ)*(∫ t : ℝ in (0)..1, t^i * (1-t)^j) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_natCast]
    exact h.trans (congrArg (fun z : ℂ => ((i+j+1) !:ℂ)*z) he)
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hr.symm)

/-- Every entry of the reflected Appell form has the stated Beta coefficient. -/
theorem reflected_coefficient (i j : ℕ) :
    (∫ t : ℝ in (0)..1, (t^i/(i !:ℝ)) * ((1-t)^j/(j !:ℝ))) = 1/((i+j+1) !:ℝ) := by
  have he : (fun t : ℝ => (t^i/(i !:ℝ)) * ((1-t)^j/(j !:ℝ))) =
      fun t : ℝ => (1/((i !:ℝ)*(j !:ℝ))) * (t^i*(1-t)^j) := by
    funext t
    ring
  rw [he,intervalIntegral.integral_const_mul,beta_nat i j]
  field_simp [show (i !:ℝ) ≠ 0 by positivity,show (j !:ℝ) ≠ 0 by positivity]

def moment (Θ : ℝ → ℝ) (n : ℕ) : ℝ := (∫ x in Ioi 0, x^n * Θ x) / (n !:ℝ)

def unsigned (m : ℕ → ℝ) (i j : ℕ) : ℝ := ((i+j).choose i:ℝ)*m (i+j+1)
def reflected (m : ℕ → ℝ) (i j : ℕ) : ℝ := m (i+j+1)
def plus (m : ℕ → ℝ) (i j : ℕ) : ℝ := (unsigned m i j + reflected m i j)/2
def minus (m : ℕ → ℝ) (i j : ℕ) : ℝ := (unsigned m i j - reflected m i j)/2

/-- The normalized contrast of a pure degree is the reciprocal of the central
Pascal coefficient. The completed moment cancels from the quotient. -/
theorem monomial_contrast (m : ℕ → ℝ) (n : ℕ) (hm : m (2*n+1) ≠ 0) :
    (plus m n n - minus m n n)/(plus m n n + minus m n n) = 1/(n.centralBinom:ℝ) := by
  have hn : n+n = 2*n := by omega
  have hc : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast n.centralBinom_ne_zero
  simp only [plus,minus,unsigned,reflected,hn,← Nat.centralBinom_eq_two_mul_choose]
  field_simp [hm,hc]
  ring

theorem monomial_margin (m : ℕ → ℝ) (n : ℕ) (hm : m (2*n+1) ≠ 0) :
    1 - minus m n n / plus m n n = 2/((n.centralBinom:ℝ)+1) := by
  have hn : n+n = 2*n := by omega
  have hc : (0:ℝ) < n.centralBinom := by exact_mod_cast n.centralBinom_pos
  simp only [plus,minus,unsigned,reflected,hn,← Nat.centralBinom_eq_two_mul_choose]
  have hd : (n.centralBinom:ℝ)*m (2*n+1)+m (2*n+1) ≠ 0 := by
    rw [← add_one_mul]
    exact mul_ne_zero (by positivity) hm
  field_simp [hd,(add_pos hc zero_lt_one).ne']
  ring

/-- A bound E₋ ≤ κ E₊ for all polynomials must allow κ ≥ 1, since it must
hold on every monomial. All theta moments used here are the same moments. -/
theorem no_uniform_gap_on_monomials (m : ℕ → ℝ) (hm : ∀ n, 0 < m (2*n+1))
    {κ : ℝ} (h : ∀ n, minus m n n ≤ κ * plus m n n) : 1 ≤ κ := by
  by_contra! hk
  let d := 1 - κ
  have hd : 0 < d := sub_pos.mpr hk
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have hChoose : 2*n ≤ n.centralBinom := by
    simpa only [Nat.choose_one_right] using Nat.choose_le_centralBinom 1 n
  have hChoose' : (2:ℝ)*(n:ℝ) ≤ n.centralBinom := by exact_mod_cast hChoose
  have hprod : 1 < (n:ℝ)*d := (div_lt_iff₀ hd).mp hn
  have hc : (0:ℝ) < (n.centralBinom:ℝ)+1 := by positivity
  have hval : 2 < d*((n.centralBinom:ℝ)+1) := by
    have hb := mul_le_mul_of_nonneg_left hChoose' hd.le
    nlinarith only [hb,hprod,hd]
  have hsmall := (div_lt_iff₀ hc).mpr hval
  have hp : 0 < plus m n n := by
    unfold plus unsigned reflected
    rw [show n+n=2*n by omega]
    have hpos := hm n
    positivity
  have hrel := (div_le_iff₀ hp).mpr (h n)
  rw [← monomial_margin m n (hm n).ne'] at hsmall
  dsimp [d] at hsmall
  linarith

private theorem uniform_margin_of_finite_strict_contraction {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : V →L[ℝ] V)
    (h : ∀ v : V, v ≠ 0 → ‖A v‖ < ‖v‖) : ∃ c : ℝ, c < 1 ∧ ∀ v, ‖A v‖^2 ≤ c * ‖v‖^2 := by
  obtain ⟨u,hu,huMax⟩ := (isCompact_closedBall (0:V) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ A.continuous.norm.continuousOn
  have hU : ‖A u‖ < 1 := by
    by_cases hz : u = 0
    · simp [hz]
    · exact (h u hz).trans_le (by simpa only [mem_closedBall,dist_zero_right] using hu)
  refine ⟨‖A u‖^2,(pow_lt_pow_left₀ hU (norm_nonneg _) (by decide : 2 ≠ 0)).trans_eq (by norm_num),?_⟩
  intro v
  by_cases hz : v = 0
  · simp [hz]
  · have hv : 0 < ‖v‖ := norm_pos_iff.mpr hz
    have hvb : ‖v‖⁻¹ • v ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
    have hs := huMax hvb
    change ‖A (‖v‖⁻¹ • v)‖ ≤ ‖A u‖ at hs
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv), ← div_eq_inv_mul] at hs
    have hn := (div_le_iff₀ hv).mp hs
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- An exact norm comparison for every degree cannot come from one strictly
damped finite-dimensional operator reproducing both normalized route energies. -/
theorem no_strict_finite_norm_transport {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (m : ℕ → ℝ) (hm : ∀ n, 0 < m (2*n+1))
    (A : V →L[ℝ] V) (h : ∀ v : V, v ≠ 0 → ‖A v‖ < ‖v‖) (v : ℕ → V)
    (hp : ∀ n, ‖v n‖^2 = plus m n n) (hn : ∀ n, ‖A (v n)‖^2 = minus m n n) : False := by
  obtain ⟨c,hc,H⟩ := uniform_margin_of_finite_strict_contraction A h
  apply (not_le_of_gt hc) (no_uniform_gap_on_monomials m hm ?_)
  intro n
  simpa only [hp n,hn n] using H (v n)

/-- The inverse Pascal coefficients cannot supply positivity by entrywise
weighting alone. This evaluates their degree-one quadratic form exactly. -/
theorem inverse_pascal_form_degree_one :
    (1:ℝ)/((Nat.choose 0 0):ℝ) - (1:ℝ)/((Nat.choose 1 0):ℝ) -
      (1:ℝ)/((Nat.choose 1 1):ℝ) + (1:ℝ)/((Nat.choose 2 1):ℝ) = -1/2 := by
  norm_num [Nat.choose]

def linearAppell (x c t : ℝ) : ℝ := x*t-c

def linearReflection (x c : ℝ) : ℝ :=
  ∫ t : ℝ in (0)..1, linearAppell x c t * linearAppell x c (1-t)

/-- Exact signed energy of the degree-one residual at one internal scale. -/
theorem linear_reflection (x c : ℝ) : linearReflection x c = x^2/6-c*x+c^2 := by
  let F := fun t : ℝ => -(x^2/3)*t^3 + (x^2/2)*t^2 + (c^2-c*x)*t
  have hder (t : ℝ) : HasDerivAt F (linearAppell x c t * linearAppell x c (1-t)) t := by
    have ht := hasDerivAt_id t
    have H := ((((ht.pow 3).const_mul (-(x^2/3))).add ((ht.pow 2).const_mul (x^2/2))).add
      (ht.const_mul (c^2-c*x)))
    convert H using 1
    · funext y
      simp only [F, Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num [linearAppell] <;> ring
  have hint : IntervalIntegrable (fun t => linearAppell x c t * linearAppell x c (1-t)) volume 0 1 := by
    have hc : Continuous (fun t => linearAppell x c t * linearAppell x c (1-t)) := by
      unfold linearAppell
      fun_prop
    exact hc.intervalIntegrable _ _
  rw [linearReflection,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint]
  dsimp [F]
  ring

/-- For the actual first residual coefficient m₂/m₁, at scale 2m₂/m₁ the
Appell image is purely reflection-odd. Its local reflected form is negative. -/
theorem first_residual_has_inward_scale (m : ℕ → ℝ) (hm₁ : 0 < m 1) (hm₂ : 0 < m 2) :
    let c := m 2 / m 1
    0 < 2*c ∧ (∀ t : ℝ, linearAppell (2*c) c (1-t) = -linearAppell (2*c) c t) ∧
    linearReflection (2*c) c = -c^2/3 ∧ linearReflection (2*c) c < 0 := by
  have hc := div_pos hm₂ hm₁
  dsimp only
  refine ⟨by positivity,fun t => by unfold linearAppell; ring,?_ ,?_⟩
  · rw [linear_reflection]; ring
  · rw [linear_reflection]
    nlinarith only [sq_pos_of_pos hc]

/-- The scale integral retains the exact theta coefficients and all cross terms. -/
theorem integrated_linear_reflection (Θ : ℝ → ℝ) (c : ℝ)
    (h₁ : IntegrableOn (fun x : ℝ => x*Θ x) (Ioi 0))
    (h₂ : IntegrableOn (fun x : ℝ => x^2*Θ x) (Ioi 0))
    (h₃ : IntegrableOn (fun x : ℝ => x^3*Θ x) (Ioi 0)) :
    (∫ x in Ioi 0, x*Θ x*linearReflection x c) = moment Θ 3 - 2*c*moment Θ 2 + c^2*moment Θ 1 := by
  have he : (fun x : ℝ => x*Θ x*linearReflection x c) = fun x : ℝ =>
      (1/6)*(x^3*Θ x)+(-c)*(x^2*Θ x)+c^2*(x*Θ x) := by
    funext x
    rw [linear_reflection]
    ring
  rw [he]
  let f₃ := fun x : ℝ => (1/6)*(x^3*Θ x)
  let f₂ := fun x : ℝ => (-c)*(x^2*Θ x)
  let f₁ := fun x : ℝ => c^2*(x*Θ x)
  have hi₃ : IntegrableOn f₃ (Ioi 0) := h₃.const_mul _
  have hi₂ : IntegrableOn f₂ (Ioi 0) := h₂.const_mul _
  have hi₁ : IntegrableOn f₁ (Ioi 0) := h₁.const_mul _
  change (∫ x in Ioi 0, (f₃+f₂+f₁) x) = _
  have h32 : (∫ x in Ioi 0, (f₃+f₂) x) = (∫ x in Ioi 0, f₃ x) + (∫ x in Ioi 0, f₂ x) :=
    integral_add hi₃ hi₂
  have h321 : (∫ x in Ioi 0, (f₃+f₂+f₁) x) = (∫ x in Ioi 0, (f₃+f₂) x) + (∫ x in Ioi 0, f₁ x) :=
    integral_add (hi₃.add hi₂) hi₁
  rw [h321,h32]
  dsimp only [f₃,f₂,f₁]
  rw [integral_const_mul,integral_const_mul,integral_const_mul]
  norm_num [moment,Nat.factorial]
  ring

/-- Its integrated value is the exact first shifted Schur pivot. -/
theorem first_residual_integrated (Θ : ℝ → ℝ) (hn : moment Θ 1 ≠ 0)
    (h₁ : IntegrableOn (fun x : ℝ => x*Θ x) (Ioi 0))
    (h₂ : IntegrableOn (fun x : ℝ => x^2*Θ x) (Ioi 0))
    (h₃ : IntegrableOn (fun x : ℝ => x^3*Θ x) (Ioi 0)) :
    (∫ x in Ioi 0, x*Θ x*linearReflection x (moment Θ 2 / moment Θ 1)) =
      moment Θ 3 - (moment Θ 2)^2 / moment Θ 1 := by
  rw [integrated_linear_reflection Θ _ h₁ h₂ h₃]
  field_simp [hn]
  ring

/-- The finite polynomial x times the reflected Appell energy at scale x.
The coefficients are the exact beta coefficients. -/
def reflectedProfile {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (c i * c j / ((i.val+j.val+1) !:ℝ)) * x^(i.val+j.val+1)

def appellImage {N : ℕ} (c : Fin N → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin N, c i * ((x*t)^i.val / (i.val !:ℝ))

theorem reflected_profile_eq {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    x * (∫ t : ℝ in (0)..1, appellImage c x t * appellImage c x (1-t)) = reflectedProfile c x := by
  let f (i j : Fin N) (t : ℝ) := (c i*c j*x^(i.val+j.val)) *
    (t^i.val/(i.val !:ℝ) * ((1-t)^j.val/(j.val !:ℝ)))
  have hInt (i j : Fin N) : IntervalIntegrable (f i j) volume 0 1 := by
    have h : Continuous (f i j) := by unfold f; fun_prop
    exact h.intervalIntegrable _ _
  have hf : (fun t => appellImage c x t * appellImage c x (1-t)) = fun t => ∑ i : Fin N, ∑ j : Fin N, f i j t := by
    funext t
    unfold appellImage
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [pow_add,mul_pow,mul_pow]
    ring
  have hIntSum : (∫ t : ℝ in (0)..1, ∑ i : Fin N, ∑ j : Fin N, f i j t) =
      ∑ i : Fin N, ∑ j : Fin N, ∫ t : ℝ in (0)..1, f i j t := by
    have hI (i : Fin N) : IntervalIntegrable (fun t => ∑ j : Fin N, f i j t) volume 0 1 := by
      have he : (fun t => ∑ j : Fin N, f i j t) = ∑ j : Fin N, f i j := by
        ext t
        simp only [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum Finset.univ (fun j _ => hInt i j)
    rw [intervalIntegral.integral_finset_sum (fun i _ => hI i)]
    apply Finset.sum_congr rfl
    intro i _
    exact intervalIntegral.integral_finset_sum (fun j _ => hInt i j)
  rw [hf,hIntSum,reflectedProfile]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∫ t in (0:ℝ)..1, f i j t) =
    (c i*c j*x^(i.val+j.val)) * (∫ t : ℝ in (0)..1, t^i.val/(i.val !:ℝ) * ((1-t)^j.val/(j.val !:ℝ))) by
    unfold f
    exact intervalIntegral.integral_const_mul .., reflected_coefficient,pow_succ]
  ring

def polynomialValue {N : ℕ} (c : Fin N → ℝ) (t : ℝ) : ℝ := ∑ i : Fin N, c i * t^i.val

private theorem exp_monomial_integrable {rate : ℝ} (hrate : 0 < rate) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x^n * Real.exp (-(rate*x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := rate)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hrate
  simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using h

private theorem exp_monomial_integral {rate : ℝ} (hrate : 0 < rate) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * Real.exp (-(rate*x))) = (1/rate)^(n+1) * (n !:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hrate
  have hpow : (1/rate : ℝ)^((n:ℝ)+1) = (1/rate)^(n+1:ℕ) := by
    rw [← Nat.cast_succ,Real.rpow_natCast]
  simpa only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial,hpow] using h

private theorem profile_integrable {N : ℕ} (c : Fin N → ℝ) {rate : ℝ} (hrate : 0 < rate) :
    IntegrableOn (fun x : ℝ => reflectedProfile c x * Real.exp (-(rate*x))) (Ioi 0) := by
  simp only [reflectedProfile,Finset.sum_mul,mul_assoc]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (exp_monomial_integrable hrate (i.val+j.val+1)).const_mul _))

/-- A positive exponential weight turns the complete reflected profile into
an exact square, at every degree. There is no restriction on the coefficients. -/
theorem exp_weighted_reflection {N : ℕ} (c : Fin N → ℝ) {rate : ℝ} (hrate : 0 < rate) :
    (∫ x : ℝ in Ioi 0, reflectedProfile c x * Real.exp (-(rate*x))) =
      (1/rate)^2 * polynomialValue c (1/rate)^2 := by
  let f (i j : Fin N) (x : ℝ) :=
    (c i*c j / ((i.val+j.val+1) !:ℝ)) * (x^(i.val+j.val+1)*Real.exp (-(rate*x)))
  have hInt (i j : Fin N) : IntegrableOn (f i j) (Ioi 0) :=
    (exp_monomial_integrable hrate (i.val+j.val+1)).const_mul _
  have he : (fun x => reflectedProfile c x * Real.exp (-(rate*x))) = fun x => ∑ i : Fin N, ∑ j : Fin N, f i j x := by
    funext x
    simp only [reflectedProfile,Finset.sum_mul,mul_assoc,f]
  rw [he]
  have hf : (∫ x in Ioi 0, ∑ i : Fin N, ∑ j : Fin N, f i j x) =
      ∑ i : Fin N, ∑ j : Fin N, ∫ x in Ioi 0, f i j x := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finset_sum _ (fun j _ => hInt i j)
  rw [hf,polynomialValue,pow_two (∑ i : Fin N, c i * (1/rate)^i.val)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x : ℝ in Ioi 0, (c i*c j / ((i.val+j.val+1) !:ℝ)) * (x^(i.val+j.val+1)*Real.exp (-(rate*x)))) = _
  rw [integral_const_mul,exp_monomial_integral hrate, pow_add (1/rate) (i.val+j.val+1) 1,
    pow_add (1/rate) (i.val+j.val) 1,pow_add (1/rate) i.val j.val]
  field_simp [show ((i.val+j.val+1) !:ℝ) ≠ 0 by positivity] <;> ring

/-- A nonzero polynomial with a positive real root has a strictly negative
reflected profile somewhere on the positive scale axis. -/
theorem positive_root_forces_inward_profile {N : ℕ} (c : Fin N → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hroot : polynomialValue c (1/a) = 0)
    (hnonroot : polynomialValue c (1/b) ≠ 0) : ∃ x : ℝ, 0 < x ∧ reflectedProfile c x < 0 := by
  by_contra! h
  let μ := volume.restrict (Ioi (0:ℝ))
  have hpos : ∀ᵐ x ∂μ, 0 ≤ reflectedProfile c x * Real.exp (-(a*x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (h x hx) (Real.exp_pos _).le
  have hzero : (∫ x in Ioi 0, reflectedProfile c x * Real.exp (-(a*x))) = 0 := by
    rw [exp_weighted_reflection c ha,hroot,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hzero' := (integral_eq_zero_iff_of_nonneg_ae hpos (profile_integrable c ha)).mp hzero
  have hz : (fun x => reflectedProfile c x * Real.exp (-(b*x))) =ᵐ[μ] 0 := by
    filter_upwards [hzero'] with x hx
    have hp : reflectedProfile c x = 0 := (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'
    simp [hp]
  have he := integral_congr_ae hz
  change (∫ x in Ioi 0, reflectedProfile c x * Real.exp (-(b*x))) = (∫ _ : ℝ, (0:ℝ) ∂μ) at he
  rw [exp_weighted_reflection c hb,integral_zero] at he
  exact (mul_ne_zero (pow_ne_zero _ (one_div_ne_zero hb.ne')) (pow_ne_zero _ hnonroot)) he

end Wells.AppellContribution
end

#print axioms Wells.AppellContribution.reflected_coefficient
#print axioms Wells.AppellContribution.monomial_contrast
#print axioms Wells.AppellContribution.monomial_margin
#print axioms Wells.AppellContribution.no_uniform_gap_on_monomials
#print axioms Wells.AppellContribution.no_strict_finite_norm_transport
#print axioms Wells.AppellContribution.inverse_pascal_form_degree_one
#print axioms Wells.AppellContribution.linear_reflection
#print axioms Wells.AppellContribution.first_residual_has_inward_scale
#print axioms Wells.AppellContribution.first_residual_integrated
#print axioms Wells.AppellContribution.reflected_profile_eq
#print axioms Wells.AppellContribution.exp_weighted_reflection
#print axioms Wells.AppellContribution.positive_root_forces_inward_profile
