module

public import Mathlib
public import Theorem6_RadialReturn

@[expose] public section

/-! # The infinite Pascal–Hasse tail
The row at index n is equation (16). The integral here retains every later row.
-/
open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators
open Wells.Current Wells.HeightShift Wells.RadialReturn
noncomputable section
namespace Wells.HasseTail

def d (t : ℝ) := Real.exp (-t)
def r (t : ℝ) := (1-d t)/2
def f (t : ℝ) := d t/(1+d t)
/-- Full remaining kernel e^(−t)/(1+e^(−t)) times ((1−e^(−t))/2)^N. -/
def tailKernel (N : ℕ) (t : ℝ) : ℂ := (f t*(r t)^N : ℝ)
/-- Kernel of the finite Pascal row in equation (17). -/
def rowKernel (n : ℕ) (t : ℝ) : ℂ := (d t/2*(r t)^n : ℝ)

private lemma d_pos (t : ℝ) : 0 < d t := Real.exp_pos _
private lemma d_lt {t : ℝ} (ht : 0 < t) : d t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
private lemma r_pos {t : ℝ} (ht : 0 < t) : 0 < r t := by unfold r; linarith [d_lt ht]
private lemma r_lt (t : ℝ) : r t < 1/2 := by unfold r; linarith [d_pos t]
private lemma exp_mode (k : ℕ) (t : ℝ) :
    Real.exp (-((k:ℝ)+1)*t) = d t^(k+1) := by
  unfold d
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma row_expansion (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n+1), ((-1:ℂ)^k * n.choose k / 2^(n+1)) *
      (Real.exp (-((k:ℝ)+1)*t) : ℝ) = rowKernel n t := by
  simp_rw [exp_mode]
  let u : ℂ := d t
  have ha := add_pow (-u) 1 n
  simp only [one_pow, mul_one, neg_eq_neg_one_mul u, mul_pow] at ha
  unfold rowKernel r
  push_cast
  change _ = u/2*((1-u)/2)^n
  have he : 1-u = -1*u+1 := by ring
  rw [he, div_pow, ha, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (-1:ℂ)^k*n.choose k/2^(n+1)*u^(k+1) = _
  rw [pow_succ u, pow_succ (2:ℂ) n]
  ring

/-- Equation (17) for the exact finite row, obtained by taking the Mellin
transform of its binomial expansion. -/
theorem row_mellin (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Gamma s * row n s = mellin (rowKernel n) s := by
  let a (k : Fin (n+1)) : ℂ := (-1:ℂ)^(k:ℕ)*n.choose k/2^(n+1)
  let p (k : Fin (n+1)) : ℝ := (k:ℕ)+1
  have H := hasSum_mellin (a:=a) (p:=p) (F:=rowKernel n)
    (fun k => Or.inr (by dsimp [p]; positivity)) hs
    (fun t _ => by
      convert hasSum_fintype _ using 1
      have ht := (row_expansion n t).symm
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ((-1:ℂ)^k * n.choose k / 2^(n+1)) *
          (Real.exp (-((k:ℝ)+1)*t) : ℝ)) (n+1)] at ht
      exact ht)
    ((hasSum_fintype _).summable)
  rw [← H.tsum_eq, tsum_fintype]
  dsimp [a,p]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Gamma s * ((-1:ℂ)^k*n.choose k/2^(n+1)) /
    ((k:ℂ)+1)^s) (n+1), row, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mode, cpow_neg]
  ring

private def base (s : ℂ) (t : ℝ) : ℂ := (d t : ℂ)*(t:ℂ)^(s-1)
private theorem base_int {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (base s) (Ioi 0) := Complex.GammaIntegral_convergent hs

private def term (s : ℂ) (N n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^(s-1)*rowKernel (n+N) t

private theorem term_bound {s : ℂ} (N n : ℕ) {t : ℝ} (ht : 0<t) :
    ‖term s N n t‖ ≤ (1/2:ℝ)^n * ‖base s t‖ := by
  have hr := r_pos ht
  have hrle : (r t)^N ≤ 1 := pow_le_one₀ hr.le (by linarith [r_lt t])
  have hd := d_pos t
  have hn := pow_le_pow_left₀ hr.le (r_lt t).le n
  have hrow : 0 ≤ d t / 2 * (r t) ^ (n + N) :=
    mul_nonneg (div_nonneg hd.le (by norm_num)) (pow_nonneg hr.le _)
  rw [term,base,rowKernel,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hd,abs_of_nonneg hrow,pow_add]
  calc
    _ ≤ ‖(t:ℂ)^(s-1)‖ * (d t * ((1/2:ℝ)^n * 1)) := by
      gcongr
      linarith
    _ = _ := by ring

private theorem term_meas {s : ℂ} (hs : 0<s.re) (N n : ℕ) :
    AEStronglyMeasurable (term s N n) (volume.restrict (Ioi 0)) := by
  have h : ∀ t : ℝ, term s N n t = base s t * ((r t)^(n+N)/2 : ℝ) := by
    intro t; unfold term base rowKernel; push_cast; ring
  rw [show term s N n = _ from funext h]
  apply (base_int hs).1.mul
  exact (continuous_ofReal.comp (by unfold r d; fun_prop : Continuous
    (fun t : ℝ => (r t)^(n+N)/2))).aestronglyMeasurable

private theorem point_sum (s : ℂ) (N : ℕ) {t : ℝ} (ht : 0<t) :
    HasSum (fun n => term s N n t) ((t:ℂ)^(s-1)*tailKernel N t) := by
  let z : ℂ := r t
  have hz : ‖z‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (r_pos ht)]; linarith [r_lt t]
  have H := (hasSum_geometric_of_norm_lt_one hz).mul_left ((t:ℂ)^(s-1)*(d t/2)*z^N)
  convert H using 1
  · ext n; unfold term rowKernel; push_cast; rw [pow_add]; dsimp [z]; ring
  · have hd : (1+(d t : ℂ)) ≠ 0 := by
      exact_mod_cast (by linarith [d_pos t] : 1+d t ≠ 0)
    have hbase : 1-z = (1+(d t : ℂ))/2 := by dsimp [z,r]; push_cast; ring
    rw [hbase, inv_div]
    unfold tailKernel f; push_cast
    change (t:ℂ)^(s-1) * ((d t : ℂ)/(1+d t) * z^N) = _
    field_simp [hd] <;> ring

/-- The infinite tail after N rows, with the geometric factor retained. -/
theorem hasse_tail (N : ℕ) {s : ℂ} (hs : 0<s.re) :
    HasSum (fun n => row (n+N) s) (mellin (tailKernel N) s / Gamma s) := by
  let b (n : ℕ) (t : ℝ) := (1/2:ℝ)^n * ‖base s t‖
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have H := hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0))
    (F:=term s N) (f:=fun t => (t:ℂ)^(s-1)*tailKernel N t) b (term_meas hs N)
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => term_bound N n ht))
    (Eventually.of_forall fun t => (hg.mul_right ‖base s t‖).summable)
    (by have he (t : ℝ) := (hg.mul_right ‖base s t‖).tsum_eq
        dsimp [b]; simp_rw [he]; exact (base_int hs).norm.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => point_sum s N ht))
  have he (n : ℕ) : ∫ t in Ioi 0, term s N n t = Gamma s*row (n+N) s :=
    (row_mellin (n+N) hs).symm
  simp_rw [he] at H
  exact (H.div_const (Gamma s)).congr_fun fun n => by
    simp [mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos hs)]

private lemma f_ctrl (t : ℝ) : 0 < f t ∧ f t ≤ d t ∧ f t ≤ 1 := by
  have h := d_pos t
  unfold f
  refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_, (div_le_iff₀ (by linarith)).mpr ?_⟩
  · nlinarith [sq_nonneg (d t)]
  · linarith

private lemma fzero (t : ℝ) : tailKernel 0 t = (f t : ℂ) := by simp [tailKernel]
private lemma Km_analytic (N : ℕ) {s : ℂ} (hs : 0<s.re) : AnalyticAt ℂ (mellin (tailKernel N)) s := by
  have hc : Continuous (tailKernel N) := by unfold tailKernel f r d; fun_prop (disch := first | positivity | intro u; positivity)
  have bound {t : ℝ} (ht : 0<t) : ‖tailKernel N t‖ ≤ f t := by
    rw [tailKernel,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_ctrl t).1.le (pow_nonneg (r_pos ht).le _))]
    exact mul_le_of_le_one_right (f_ctrl t).1.le (pow_le_one₀ (r_pos ht).le (by linarith [r_lt t]))
  have hd (z : ℂ) (hz : 0<z.re) : DifferentiableAt ℂ (mellin (tailKernel N)) z := by
    apply mellin_differentiableAt_of_isBigO_rpow_exp (a:=1) (b:=0) zero_lt_one
    · exact hc.continuousOn.locallyIntegrableOn measurableSet_Ioi
    · apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),d] using (bound ht).trans (f_ctrl t).2.1
    · apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
      simpa using (bound ht).trans (f_ctrl t).2.2
    · exact hz
  exact analyticAt_iff_eventually_differentiableAt.mpr
    ((continuous_re.tendsto s).eventually (eventually_gt_nhds hs) |>.mono hd)

private lemma zsum {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => 1/((n:ℂ)+1)^s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  apply Summable.hasSum
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)

private lemma powers_real (k : ℕ) (t : ℝ) :
    Real.exp (-(2*((k:ℝ)+1))*t) = ((d t)^2) ^ (k+1) := by
  rw [← pow_mul]
  unfold d
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma zeta_mellin_right {s : ℂ} (hs : 1<s.re) :
    mellin (tailKernel 0) s = Gamma s*(1-(2:ℂ)^(1-s))*riemannZeta s := by
  let a : ℕ ⊕ ℕ → ℂ := Sum.elim (fun _ => 1) (fun _ => -2)
  let p : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => (n:ℝ)+1) (fun n => 2*((n:ℝ)+1))
  have hp (i) : 0 < p i := by cases i <;> dsimp [p] <;> positivity
  have hterms : ∀ t ∈ Ioi (0:ℝ), HasSum (fun i => a i*(Real.exp (-(p i)*t) : ℝ)) (tailKernel 0 t) := by
    intro t ht
    let u : ℂ := d t
    have hu : ‖u‖ < 1 := by
      rw [norm_real,Real.norm_eq_abs,abs_of_pos (d_pos t)]; exact d_lt ht
    have hu2 : ‖u^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
    have h1 : HasSum ((fun i => a i*(Real.exp (-(p i)*t) : ℝ)) ∘ Sum.inl) (u*(1-u)⁻¹) := by
      apply ((hasSum_geometric_of_norm_lt_one hu).mul_left u).congr_fun
      intro n; simp only [Function.comp_apply,a,p,Sum.elim_inl,one_mul,exp_mode,ofReal_pow,pow_succ,ofReal_mul]; dsimp [u]; ring
    have h2 : HasSum ((fun i => a i*(Real.exp (-(p i)*t) : ℝ)) ∘ Sum.inr) ((-2*u^2)*(1-u^2)⁻¹) := by
      apply ((hasSum_geometric_of_norm_lt_one hu2).mul_left (-2*u^2)).congr_fun
      intro n; simp only [Function.comp_apply,a,p,Sum.elim_inr,powers_real,ofReal_pow,pow_succ,ofReal_mul]; dsimp [u]; ring
    convert h1.sum h2 using 1
    have hne : 1-u ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h] at hu; simp at hu)
    have hpos : 1+u ≠ 0 := by dsimp [u]; exact_mod_cast (by linarith [d_pos t] : 1+d t ≠ 0)
    rw [fzero,show 1-u^2=(1-u)*(1+u) by ring]
    unfold f
    push_cast
    change u/(1+u) = _
    field_simp [hne,hpos] <;> ring
  have hσ : Summable (fun n : ℕ => 1/((n:ℝ)+1)^s.re) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hn : Summable (fun i => ‖a i‖ / (p i)^s.re) := by
    apply HasSum.summable
    apply HasSum.sum (a:=∑' n : ℕ, 1/((n:ℝ)+1)^s.re)
      (b:=(2/(2:ℝ)^s.re)*(∑' n : ℕ, 1/((n:ℝ)+1)^s.re))
    · simpa [a,p,Function.comp_def] using hσ.hasSum
    · apply (hσ.hasSum.mul_left (2/(2:ℝ)^s.re)).congr_fun
      intro n
      simp [a,p,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤n+1)]
      ring
  have hm := hasSum_mellin (a:=a) (p:=p) (fun i=>Or.inr (hp i)) (zero_lt_one.trans hs) hterms hn
  let c := -2/((2:ℂ)^s)
  have hc : c = -(2:ℂ)^(1-s) := by rw [cpow_sub _ _ (by norm_num : (2:ℂ)≠0),cpow_one]; dsimp [c]; ring
  have hh : HasSum (fun i => Gamma s * a i / (p i : ℂ)^s)
        (Gamma s*riemannZeta s + (Gamma s*c)*riemannZeta s) := by
    apply HasSum.sum
    · apply ((zsum hs).mul_left (Gamma s)).congr_fun
      intro n; simp [p,a]; ring
    · apply ((zsum hs).mul_left (Gamma s*c)).congr_fun
      intro n
      simp only [Function.comp_apply,p,a,Sum.elim_inr,ofReal_mul,ofReal_add,ofReal_natCast,ofReal_one]
      have hp2 := mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤n+1) s
      push_cast at hp2
      push_cast
      rw [hp2]
      dsimp [c]; ring
  rw [hm.unique hh,hc]
  ring

private def lhs (s : ℂ) := s*(s-1)*mellin (tailKernel 0) s
private def rhs (s : ℂ) := 2*(1-(2:ℂ)^(1-s))*xi s*Gamma s*(Gammaℝ s)⁻¹

private theorem zeta_from_xi {s : ℂ} (hs : 0<s.re) (h1 : s≠1) :
    s*(s-1)*riemannZeta s = 2*xi s*(Gammaℝ s)⁻¹ := by
  have h0 : s≠0 := by intro h; simp [h] at hs
  rw [riemannZeta_def_of_ne_zero h0,xi_eq_completed h0 h1]; ring

private theorem analytic_identity {s : ℂ} (hs : 0<s.re) : lhs s = rhs s := by
  let U := {z : ℂ | 0<z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ lhs U := by
    intro z hz
    exact (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (Km_analytic 0 hz)
  have hx (z : ℂ) : DifferentiableAt ℂ xi z := by
    unfold xi
    exact ((differentiable_const (1:ℂ)).add ((differentiable_id.mul
      (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)).differentiableAt.div_const 2
  have hR : AnalyticOnNhd ℂ rhs U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hg := differentiableAt_Gamma z (fun m h => by
      change 0<z.re at hz; rw [h,neg_re,natCast_re] at hz; linarith [Nat.cast_nonneg (α:=ℝ) m])
    have hc : DifferentiableAt ℂ (fun w : ℂ => (2:ℂ)^(1-w)) z :=
      ((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow (by norm_num)
    exact (((((differentiableAt_const (2:ℂ)).mul ((differentiableAt_const (1:ℂ)).sub hc)).mul (hx z)).mul hg).mul
      differentiable_Gammaℝ_inv.differentiableAt)
  apply hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (z₀:=2) (by norm_num [U]) _ hs
  filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
    (eventually_gt_nhds (by norm_num : 1<(2:ℂ).re))] with z hz
  have h1 : z≠1 := by intro h; simp [h] at hz
  have he := zeta_from_xi (zero_lt_one.trans hz) h1
  unfold lhs rhs; rw [zeta_mellin_right hz]
  linear_combination (Gamma z*(1-(2:ℂ)^(1-z)))*he

/-- Identification with the actual zeta function in the open critical strip,
and throughout the positive half-plane away from the removable point s=1. -/
theorem hasse_eta {s : ℂ} (hs : 0<s.re) (h1 : s≠1) :
    HasSum (fun n => row n s) ((1-(2:ℂ)^(1-s))*riemannZeta s) := by
  have h0 : s≠0 := by intro h; simp [h] at hs
  have he := analytic_identity hs
  have hz := zeta_from_xi hs h1
  have hm : mellin (tailKernel 0) s = Gamma s*((1-(2:ℂ)^(1-s))*riemannZeta s) := by
    apply mul_left_cancel₀ (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    unfold lhs rhs at he
    linear_combination he - ((1-(2:ℂ)^(1-s))*Gamma s)*hz
  simpa [hm,Gamma_ne_zero_of_re_pos hs] using hasse_tail 0 hs

/-- The infinite tail expressed directly as a sum of finite Pascal rows. -/
def tail (N : ℕ) (s : ℂ) : ℂ := ∑' n, row (n+N) s

theorem true_eta_tail {s : ℂ} (hs : 0<s.re) (h1 : s≠1) :
    tail 2 s = etaTailTwo (s-1/2) := by
  have hh := hasse_eta hs h1
  have he := hh.summable.sum_add_tsum_nat_add 2
  rw [hh.tsum_eq] at he
  rw [etaTailTwo, show (1/2:ℂ)+(s-1/2)=s by ring]
  change ∑' n, row (n+2) s = _
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] at he
  have hz : row 0 s=1/2 := by simp [row,mode]
  rw [hz] at he
  linear_combination he

def weight (N : ℕ) (t : ℝ) := r t ^ N / (1+d t)
def density (a t : ℝ) := d t*t^(a-1)/Real.Gamma a

private lemma den_pos {a t : ℝ} (ha : 0<a) (ht : 0<t) : 0 < density a t :=
  div_pos (mul_pos (d_pos t) (Real.rpow_pos_of_pos ht _)) (Real.Gamma_pos_of_pos ha)

private lemma den_int {a : ℝ} (ha : 0<a) : IntegrableOn (density a) (Ioi 0) :=
  (Real.GammaIntegral_convergent ha).div_const _

private lemma den_total {a : ℝ} (ha : 0<a) : ∫ t in Ioi 0, density a t = 1 := by
  unfold density d
  rw [integral_div, ← Real.Gamma_eq_integral ha, div_self (Real.Gamma_pos_of_pos ha).ne']

private lemma weight_cont (N : ℕ) : Continuous (weight N) := by
  unfold weight r d
  fun_prop (disch := first | positivity | intro u; positivity)

private lemma weight_ctrl (N : ℕ) {t : ℝ} (ht : 0<t) : 0 < weight N t ∧ weight N t ≤ 1 := by
  have hd := d_pos t
  have hr := r_pos ht
  have hle := pow_le_one₀ hr.le (show r t ≤ 1 by linarith [r_lt t]) (n:=N)
  unfold weight
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma weight_mono (N : ℕ) : StrictMonoOn (weight N) (Ioi 0) := by
  intro t ht u hu htu
  have hd : d u < d t := Real.exp_lt_exp.mpr (neg_lt_neg htu)
  have hr : r t ≤ r u := by unfold r; linarith
  have hu' : 0<1+d u := by linarith [d_pos u]
  exact (div_lt_div_of_pos_left (pow_pos (r_pos ht) N) hu' (by linarith : 1+d u<1+d t)).trans_le
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (r_pos ht).le hr N) hu'.le)

private lemma weighted_int {a : ℝ} (ha : 0<a) (N : ℕ) :
    IntegrableOn (fun t => density a t * weight N t) (Ioi 0) := by
  apply (den_int ha).mono' ((den_int ha).1.mul (weight_cont N).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change ‖density a t * weight N t‖ ≤ density a t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (den_pos ha ht).le (weight_ctrl N ht).1.le)]
  exact mul_le_of_le_one_right (den_pos ha ht).le (weight_ctrl N ht).2

theorem real_tail_integral (N : ℕ) {a : ℝ} (ha : 0<a) :
    tail N a = ((∫ t : ℝ in Ioi 0, density a t * weight N t : ℝ) : ℂ) := by
  rw [tail,(hasse_tail N (s:=(a:ℂ)) ha).tsum_eq,mellin, Gamma_ofReal, ← integral_div,
    ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [smul_eq_mul,show (a:ℂ)-1=((a-1:ℝ):ℂ) by push_cast; rfl,← ofReal_cpow ht.le]
  unfold tailKernel density weight f
  push_cast; ring

/-- For b>a the gamma densities have a strictly increasing likelihood ratio,
which crosses one once, at the explicitly given positive c. -/
private lemma density_cross {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∃ c : ℝ, 0<c ∧ ∀ t : ℝ, 0<t →
      (t<c → density b t < density a t) ∧ (c<t → density a t < density b t) := by
  have hb := ha.trans hab
  have gA := Real.Gamma_pos_of_pos ha
  have gB := Real.Gamma_pos_of_pos hb
  let c := (Real.Gamma b / Real.Gamma a)^(1/(b-a))
  have hg := div_pos gB gA
  have hc : 0<c := Real.rpow_pos_of_pos hg _
  have hcval : c^(b-a) = Real.Gamma b/Real.Gamma a := by
    rw [show c^(b-a)=(Real.Gamma b/Real.Gamma a)^((1/(b-a))*(b-a)) by
      rw [Real.rpow_mul hg.le]]
    rw [one_div,mul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'),Real.rpow_one]
  refine ⟨c,hc,?_⟩
  intro t ht
  have hd := d_pos t
  have hbase := Real.rpow_pos_of_pos ht (a-1)
  have he : t^(b-1) = t^(a-1)*t^(b-a) := by rw [← Real.rpow_add ht]; congr 1; ring
  unfold density
  rw [he]
  constructor
  · intro h
    have hp := Real.rpow_lt_rpow ht.le h (sub_pos.mpr hab)
    rw [hcval,lt_div_iff₀ gA] at hp
    rw [div_lt_div_iff₀ gB gA]
    calc (d t*(t^(a-1)*t^(b-a)))*Real.Gamma a
         = (d t*t^(a-1))*(t^(b-a)*Real.Gamma a) := by ring
       _ < _ := mul_lt_mul_of_pos_left hp (mul_pos hd hbase)
  · intro h
    have hp := Real.rpow_lt_rpow hc.le h (sub_pos.mpr hab)
    rw [hcval,div_lt_iff₀ gA] at hp
    rw [div_lt_div_iff₀ gA gB]
    calc (d t*t^(a-1))*Real.Gamma b
         < (d t*t^(a-1))*(t^(b-a)*Real.Gamma a) := mul_lt_mul_of_pos_left hp (mul_pos hd hbase)
       _ = _ := by ring

/-- Every infinite tail, starting at any row, is strictly increasing as a function
of positive real s. The proof compares the complete integrals. -/
theorem tail_real_strict (N : ℕ) : StrictMonoOn (fun a : ℝ => (tail N a).re) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨c,hc,hcross⟩ := density_cross ha hab
  let v (t : ℝ) := (density b t-density a t)*(weight N t - weight N c)
  let g (t : ℝ) := density b t*weight N t-density a t*weight N t
  let h (t : ℝ) := (density b t-density a t)*weight N c
  have hg : IntegrableOn g (Ioi 0) := (weighted_int hb N).sub (weighted_int ha N)
  have hh : IntegrableOn h (Ioi 0) := ((den_int hb).sub (den_int ha)).mul_const _
  have he (t : ℝ) : v t = g t - h t := by dsimp [v,g,h]; ring
  have hfun : v = fun t => g t-h t := funext he
  have hv : IntegrableOn v (Ioi 0) := hfun ▸ hg.sub hh
  have hpos (t : ℝ) (ht : c<t) : 0 < v t :=
    mul_pos (sub_pos.mpr ((hcross t (hc.trans ht)).2 ht))
      (sub_pos.mpr (weight_mono N hc (hc.trans ht) ht))
  have hnon : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ v t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rcases lt_trichotomy t c with hlt|rfl|hlt
    · exact mul_nonneg_of_nonpos_of_nonpos ((sub_neg.mpr ((hcross t ht).1 hlt)).le)
        ((sub_neg.mpr (weight_mono N ht hc hlt)).le)
    · simp [v]
    · exact (hpos t hlt).le
  have hmass : 0 < ∫ t in Ioi 0, v t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnon hv).mpr
    have hhsub : Ioo c (c+1) ⊆ Function.support v ∩ Ioi 0 :=
      fun t ht => ⟨(hpos t ht.1).ne',hc.trans ht.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo] : 0<volume (Ioo c (c+1))) (measure_mono hhsub)
  rw [hfun,integral_sub hg hh] at hmass
  have hzero : ∫ t in Ioi 0, h t = 0 := by
    dsimp [h]; rw [integral_mul_const,integral_sub (den_int hb) (den_int ha),den_total hb,den_total ha]
    ring
  dsimp [g] at hmass
  rw [hzero,sub_zero,integral_sub (weighted_int hb N) (weighted_int ha N)] at hmass
  dsimp only
  rw [real_tail_integral N ha,real_tail_integral N hb,ofReal_re,ofReal_re]
  exact sub_pos.mp hmass

/-- The two remaining sums at same-height real inputs in the open strip differ
strictly for every positive transverse displacement and every cutoff. -/
theorem real_mirrors_unequal (N : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1/2) :
    (tail N ((1/2-x:ℝ):ℂ)).re < (tail N ((1/2+x:ℝ):ℂ)).re :=
  tail_real_strict N (show 0 < 1/2-x by linarith) (show 0 < 1/2+x by linarith) (by linarith)

/-- Absolute tail control at every height; the prefactor depends on s. -/
theorem tail_bound (N : ℕ) {s : ℂ} (hs : 0<s.re) :
    ‖tail N s‖ ≤ (1/2:ℝ)^N * Real.Gamma s.re / ‖Gamma s‖ := by
  rw [tail,(hasse_tail N hs).tsum_eq,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  unfold mellin
  have hi := (Real.GammaIntegral_convergent hs).const_mul ((1/2:ℝ)^N)
  have he := norm_integral_le_of_norm_le
    (μ:=volume.restrict (Ioi 0)) (f:=fun t : ℝ => (t:ℂ)^(s-1) • tailKernel N t)
    (g:=fun t : ℝ => (1/2:ℝ)^N*(Real.exp (-t)*t^(s.re-1))) hi
  rw [integral_const_mul, ← Real.Gamma_eq_integral hs] at he
  apply he
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have hp := pow_le_pow_left₀ (r_pos ht).le (r_lt t).le N
  have hw := mul_le_mul (f_ctrl t).2.1 hp (pow_nonneg (r_pos ht).le _) (d_pos t).le
  rw [norm_smul,norm_cpow_eq_rpow_re_of_pos ht,tailKernel,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (f_ctrl t).1.le (pow_nonneg (r_pos ht).le _)),sub_re,one_re]
  simpa only [d,mul_comm,mul_left_comm,mul_assoc] using
    (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg ht.le (s.re-1)))

/-- Each genuine, absolutely convergent tail decays to zero in its row cutoff. -/
theorem tail_tends_to_zero {s : ℂ} (hs : 0<s.re) :
    Tendsto (fun N => tail N s) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => tail_bound n hs)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  simpa using (h.mul_const (Real.Gamma s.re)).div_const ‖Gamma s‖

/-- A zero limiting tail difference holds at any two inputs in the half-plane. -/
theorem limiting_tail_difference {s w : ℂ} (hs : 0<s.re) (hw : 0<w.re) :
    Tendsto (fun N => tail N w-tail N s) atTop (𝓝 0) := by
  simpa using (tail_tends_to_zero hw).sub (tail_tends_to_zero hs)

private theorem tail_analytic (N : ℕ) {s : ℂ} (hs : 0<s.re) : AnalyticAt ℂ (tail N) s := by
  have hg : AnalyticAt ℂ Gamma s := by
    apply analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(continuous_re.tendsto s).eventually (eventually_gt_nhds hs)] with w hw
    apply differentiableAt_Gamma w
    intro n h
    rw [h,neg_re,natCast_re] at hw
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply ((Km_analytic N hs).div hg (Gamma_ne_zero_of_re_pos hs)).congr
  filter_upwards [(continuous_re.tendsto s).eventually (eventually_gt_nhds hs)] with w hw
  exact (hasse_tail N hw).tsum_eq.symm

/-- At a fixed pair a<b the full tails can match only at isolated heights. -/
theorem isolated_equal_heights (N : ℕ) {a b : ℝ} (ha : 0<a) (hab : a<b) (y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] y, tail N ((b:ℂ)+t*I) ≠ tail N ((a:ℂ)+t*I) := by
  let U := {z : ℂ | -a<z.re}
  let G (z : ℂ) := tail N ((b:ℂ)+z) - tail N ((a:ℂ)+z)
  have hA : AnalyticOnNhd ℂ G U := by
    intro z hz
    change -a<z.re at hz
    apply AnalyticAt.sub
    · exact (tail_analytic N (s:=(b:ℂ)+z) (by simp only [add_re,ofReal_re]; linarith)).comp
        (analyticAt_const.add analyticAt_id)
    · exact (tail_analytic N (s:=(a:ℂ)+z) (by simp only [add_re,ofReal_re]; linarith)).comp
        (analyticAt_const.add analyticAt_id)
  let z₀ := (y:ℂ)*I
  have hmem : z₀ ∈ U := by simpa [U,z₀] using ha
  have hne := (hA z₀ hmem).eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro h
    have hG := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt (-a)).isPreconnected hmem h (by simpa [U] using ha : (0:ℂ)∈U)
    have hzero : tail N (b:ℂ) = tail N (a:ℂ) := by simpa [G,sub_eq_zero] using hG
    have hlt := tail_real_strict N (show a∈Ioi 0 from ha) (show b∈Ioi 0 from ha.trans hab) hab
    exact (ne_of_lt hlt) (congrArg Complex.re hzero.symm))
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[≠] y) (𝓝[≠] z₀) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuous_ofReal.mul continuous_const).tendsto y).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (a:=y) (s:={y}ᶜ)] with t hty
    intro he
    exact hty (ofReal_injective (mul_right_cancel₀ I_ne_zero he))
  simpa only [G,sub_ne_zero,Function.comp_apply] using ht.eventually hne

/-- The previous two-row criterion is now verified for actual infinite sums. -/
theorem true_tail_at_zero (p : Wells.XiHadamard.Zero) :
    4*tail 2 (1/2+p.1) = rowSignal p.1-3 := by
  have hup := xi_right_bound (-p.1) ((xi_even _).trans p.2)
  have hlo := xi_right_bound p.1 p.2
  have hp : 0 < ((1/2:ℂ)+p.1).re := by
    simp only [neg_re] at hup
    simp only [add_re,div_ofNat_re,one_re]; linarith
  have h1 : (1/2:ℂ)+p.1 ≠ 1 := by
    intro h
    have hv := congrArg Complex.re h
    simp only [add_re,div_ofNat_re,one_re] at hv; linarith
  rw [true_eta_tail hp h1,add_sub_cancel_left]
  exact tail_at_zero p

/-- At a pair of genuine reflected zeros the remaining rows exactly compensate
the difference already present in the first nonconstant row. -/
theorem reflected_tail_difference_at_zero (p : Wells.XiHadamard.Zero) :
    4*(tail 2 (1/2+Wells.reflect p.1)-tail 2 (1/2+p.1)) =
      rowSignal (Wells.reflect p.1)-rowSignal p.1 := by
  let p' : Wells.XiHadamard.Zero := ⟨Wells.reflect p.1, by
    rw [Wells.reflect,xi_even,Wells.XiReflection.centeredXi_conj,p.2,map_zero]⟩
  have h := true_tail_at_zero p'
  change 4*tail 2 (1/2+Wells.reflect p.1) = rowSignal (Wells.reflect p.1)-3 at h
  linear_combination h - true_tail_at_zero p

end Wells.HasseTail
end

#print axioms Wells.HasseTail.row_mellin
#print axioms Wells.HasseTail.hasse_tail
#print axioms Wells.HasseTail.hasse_eta
#print axioms Wells.HasseTail.true_eta_tail
#print axioms Wells.HasseTail.real_tail_integral
#print axioms Wells.HasseTail.tail_real_strict
#print axioms Wells.HasseTail.real_mirrors_unequal
#print axioms Wells.HasseTail.tail_bound
#print axioms Wells.HasseTail.tail_tends_to_zero
#print axioms Wells.HasseTail.limiting_tail_difference
#print axioms Wells.HasseTail.isolated_equal_heights
#print axioms Wells.HasseTail.true_tail_at_zero
#print axioms Wells.HasseTail.reflected_tail_difference_at_zero
