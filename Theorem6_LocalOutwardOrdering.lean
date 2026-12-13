module

public import Mathlib
public import Theorem6_FixedCompletion

@[expose] public section

/-! # Ordering of the two phase shares in a neighborhood of a line zero

The reduced amplitude chart has positive real derivative at the zero. On the
reflection axis its real part vanishes. Continuity and horizontal monotonicity
therefore give the direction of the contribution at nearby heights as well.
-/

open Complex Filter Set Metric
open scoped Topology ComplexConjugate
open Wells.Current Wells.FullView Wells.ForwardRateCheck Wells.ContributionOrdering
open Wells.DedekindGerms Wells.FixedCompletion

noncomputable section
namespace Wells.LocalOutwardOrdering

def point (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ)*I

private theorem point_re (x y : ℝ) : (point x y).re = x := by
  simp [point,mul_re]

private theorem point_im (x y : ℝ) : (point x y).im = y := by
  simp [point,mul_im]

private theorem dist_point_axis {p : ℂ} (hp : p.re = 0) (x y : ℝ) :
    dist (point x y) p ≤ |x| + |y-p.im| := by
  have he : point x y-p = (x:ℂ) + ((y-p.im:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [point,sub_re,sub_im,mul_re,mul_im,hp]
  rw [dist_eq_norm,he]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs])

/-- The full contrast read by the same two roots in the reduced amplitude chart. -/
private theorem contrast_chart {F w : ℂ → ℂ} {u : ℂ}
    (h : stateOf (F u) (deriv F u) = chart (w u)) :
    contrast F u = (2*(w u).re)/(1+normSq (w u)) := by
  unfold contrast phaseShares
  rw [h]
  simp only [observe,chart,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm]
  simp
  ring

/-- Strict outward ordering in a whole rectangle around a zero on a balanced axis.
The height may vary on either side of the zero's ordinate. -/
theorem outward_near_axis_zero {F B : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hp : p.re = 0) (hm : 0 < m) (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^m * B z)
    (haxis : ∀ y : ℝ, current F (point 0 y) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y-p.im| < r → x ≠ 0 →
      0 < x * contrast F (point x y) := by
  obtain ⟨w,hw,_,hwder,hchart⟩ := analytic_local_chart_of_factor hm hB hb hf
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (deriv w p).re := by
    rw [hwder.deriv,show (1/(m:ℂ)) = ((1/(m:ℝ):ℝ):ℂ) by rw [ofReal_div,ofReal_one,ofReal_natCast],ofReal_re]
    exact one_div_pos.mpr hm'
  have hcont := continuous_re.continuousAt.comp hw.deriv.continuousAt
  have hone : ∀ᶠ z in 𝓝 p, 0 < (deriv w z).re := hcont.eventually (eventually_gt_nhds hpos)
  have hnear := hw.eventually_analyticAt.and (hone.and hchart)
  obtain ⟨R,hR,H⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := R/2
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  intro x y hx hy hx0
  let U : Set ℝ := Ioo (-r) r
  let val := fun a : ℝ => (w (point a y)).re
  have good (a : ℝ) (ha : a ∈ U) : dist (point a y) p < R := by
    have hx' := abs_lt.mpr ha
    exact (dist_point_axis hp a y).trans_lt (by dsimp [r] at hx' hy; linarith)
  have hder (a : ℝ) (ha : a ∈ U) : HasDerivAt val (deriv w (point a y)).re a := by
    have h₀ := (H (good a ha)).1.differentiableAt.hasDerivAt
    have h₁ := ((hasDerivAt_id (a:ℂ)).add_const ((y:ℂ)*I))
    have h₂ := (h₀.comp (a:ℂ) h₁).comp_ofReal
    have h₃ := reCLM.hasFDerivAt.comp_hasDerivAt a h₂
    simpa [point,val,Function.comp_def] using h₃
  have hmono : StrictMonoOn val U := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun a ha => (hder a ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [isOpen_Ioo.interior_eq] at ha
      rw [(hder a ha).deriv]
      exact (H (good a ha)).2.1
  have h0 : (0:ℝ) ∈ U := ⟨neg_lt_zero.mpr hr,hr⟩
  have hxmem : x ∈ U := abs_lt.mp hx
  have h0share : contrast F (point 0 y) = 0 := by
    simp [contrast,equal_shares_of_zero_current (haxis y)]
  have h0val : val 0 = 0 := by
    rw [contrast_chart (H (good 0 h0)).2.2] at h0share
    have hn : 1+normSq (w (point 0 y)) ≠ 0 := by linarith [normSq_nonneg (w (point 0 y))]
    have hzero := (div_eq_zero_iff.mp h0share).resolve_right hn
    change (w (point 0 y)).re = 0
    linarith
  have hd : 0 < 1 + normSq (w (point x y)) := by linarith [normSq_nonneg (w (point x y))]
  rw [contrast_chart (H (good x hxmem)).2.2]
  rcases lt_or_gt_of_ne hx0 with hl | hright
  · have hv := hmono hxmem h0 hl
    rw [h0val] at hv
    exact mul_pos_of_neg_of_neg hl (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hv) hd)
  · have hv := hmono h0 hxmem hright
    rw [h0val] at hv
    exact mul_pos hright (div_pos (mul_pos (by norm_num) hv) hd)

/-- The ordinary fixed completed function satisfies the axis identity exactly. -/
theorem xi_outward_near_every_line_zero (p : Wells.XiHadamard.Zero) (hp : p.1.re = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y-p.1.im| < r → x ≠ 0 →
      0 < x * contrast centeredXi (point x y) := by
  obtain ⟨B,hB,hb,hf⟩ := Wells.XiHadamard.local_factor p
  have hfactor : centeredXi =ᶠ[𝓝 p.1] fun z => (z - p.1) ^ Wells.XiHadamard.multiplicity p * B z := by
    filter_upwards [hf] with z hz
    simpa only [smul_eq_mul] using hz
  apply outward_near_axis_zero hp (Wells.XiHadamard.mult_pos p) hB hb hfactor
  intro y
  let z := point 0 y
  have hz : Wells.SphericalObserver.mirror z = z := by
    apply Complex.ext <;> simp [z, Wells.SphericalObserver.mirror_coordinates,point_re,point_im]
  have hm := Wells.SphericalObserver.mirror_current z
  rw [hz] at hm
  linarith

variable (K : Type*) [Field K] [NumberField K]

def centeredField (Z : ℂ → ℂ) (q : ℂ) : ℂ := completed K Z ((1/2:ℂ)+q)

/-- Conjugation and the functional equation of the fixed Dedekind completion
make the two contributions equal everywhere on the axis. -/
theorem field_axis_current {Z : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hFE : ∀ s ∈ strip, completed K Z (1-s) = completed K Z s) (y : ℝ) :
    current (centeredField K Z) (point 0 y) = 0 := by
  let f := centeredField K Z
  have haxis (t : ℝ) : (f (point 0 t)).im = 0 := by
    let s := (1/2:ℂ)+point 0 t
    have hr : s.re = 1/2 := by simp only [s,add_re,div_ofNat_re,one_re,point_re,add_zero]
    have hs : s ∈ strip := by change 0 < s.re ∧ s.re < 1; rw [hr]; norm_num
    have hsc : conj s ∈ strip := hs
    have he : 1-conj s = s := by
      apply Complex.ext
      · rw [sub_re,one_re,conj_re,hr]; norm_num
      · simp
    have h := hFE (conj s) hsc
    rw [he,fixed_completion_conjugation K hZ hs] at h
    have hi := congrArg im h
    change (completed K Z s).im = 0
    rw [conj_im] at hi
    linarith
  let q := point 0 y
  let s := (1/2:ℂ)+q
  have hr : s.re = 1/2 := by simp only [s,q,add_re,div_ofNat_re,one_re,point_re,add_zero]
  have hs : s ∈ strip := by change 0 < s.re ∧ s.re < 1; rw [hr]; norm_num
  have hp : s ≠ 1 := fun e => (ne_of_lt hs.2) (by simp [e])
  have ha := (factor_on_strip K hs).1.mul ((hZ.holomorphic.analyticOnNhd isOpen_compl_singleton) s hp)
  have hshift : AnalyticAt ℂ (fun u : ℂ => (1/2:ℂ)+u) q := analyticAt_const.add analyticAt_id
  have hdiff : DifferentiableAt ℂ f q := (ha.comp (f := fun u : ℂ => 1/2+u) hshift).differentiableAt
  have hder : HasDerivAt f (deriv f q) ((y:ℂ)*I) := by
    simpa only [q,point,ofReal_zero,zero_add] using hdiff.hasDerivAt
  have hchain := (hder.comp (y:ℂ) ((hasDerivAt_id (y:ℂ)).mul_const I)).comp_ofReal
  have him := imCLM.hasFDerivAt.comp_hasDerivAt y hchain
  have hd : HasDerivAt (fun t : ℝ => (f (point 0 t)).im) (deriv f q).re y := by
    simpa [q,point,Function.comp_def,mul_im] using him
  have hzero : (fun t : ℝ => (f (point 0 t)).im) = fun _ => 0 := funext haxis
  have hreal := hd.deriv
  rw [hzero,deriv_const] at hreal
  change routeCurrent (f q) (deriv f q) = 0
  rw [equation_12,mul_re,conj_re,conj_im,← hreal,haxis y]
  ring

/-- The same local result for any field's canonical completion with its usual
functional equation, including a line zero at height zero. -/
theorem field_outward_near_every_line_zero {Z : ℂ → ℂ} (hZ : IsContinuation K Z)
    (hFE : ∀ u ∈ strip, completed K Z (1-u) = completed K Z u)
    {s : ℂ} (hs : s.re = 1/2) (hz : Z s = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y-s.im| < r → x ≠ 0 →
      0 < x * contrast (centeredField K Z) (point x y) := by
  let p := s-1/2
  let shift (u : ℂ) := 1/2+u
  have hps : shift p = s := by dsimp [shift,p]; ring
  have hp : p.re = 0 := by simp [p,sub_re,div_ofNat_re,hs]
  have hns : s ∈ strip := by change 0 < s.re ∧ s.re < 1; rw [hs]; norm_num
  have hn : s ≠ 1 := fun e => (ne_of_lt hns.2) (by simp [e])
  obtain ⟨B,hB,hb,hf⟩ := local_factor K hZ hn
  let R := fun u => factor K (shift u) * B (shift u)
  have ha : AnalyticAt ℂ shift p := analyticAt_const.add analyticAt_id
  have hr : AnalyticAt ℂ R p := by
    have h := ((factor_on_strip K hns).1.mul hB)
    rw [← hps] at h
    exact h.comp ha
  have hr₀ : R p ≠ 0 := by dsimp only [R]; rw [hps]; exact mul_ne_zero (factor_on_strip K hns).2 hb
  have hlim : Tendsto shift (𝓝 p) (𝓝 s) := by rw [← hps]; exact ha.continuousAt
  have hloc : centeredField K Z =ᶠ[𝓝 p] fun u => (u-p)^(multiplicity K hZ s hn) * R u := by
    filter_upwards [hlim.eventually hf] with u hu
    change factor K (shift u) * Z (shift u) = _
    rw [hu,show shift u-s = u-p by dsimp [shift,p]; ring]
    dsimp [R]
    ring
  obtain ⟨r,hrp,H⟩ := outward_near_axis_zero hp (multiplicity_pos K hZ hn hz) hr hr₀ hloc
    (field_axis_current K hZ hFE)
  exact ⟨r,hrp,fun x y hx hy hne => H x y hx (by simpa [p,sub_im,div_ofNat_im] using hy) hne⟩

end Wells.LocalOutwardOrdering
end

#print axioms Wells.LocalOutwardOrdering.outward_near_axis_zero
#print axioms Wells.LocalOutwardOrdering.xi_outward_near_every_line_zero
#print axioms Wells.LocalOutwardOrdering.field_axis_current
#print axioms Wells.LocalOutwardOrdering.field_outward_near_every_line_zero
