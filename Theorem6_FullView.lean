module

public import Mathlib
public import Theorem6_CompletedReadout

@[expose] public section

/-! # All three coordinates of the normalized completed pair
The longitudinal axis is the difference of the P2 and P6 energies. The two
other axes are the real and imaginary parts of their coherent cross term.
This is a coordinate representation of these amplitudes up to common phase
and scale. Any identification of transverse axes with a gate routing is separate.
-/
open Complex Filter Set
open scoped Topology ComplexConjugate BigOperators
open Wells.Current Wells.XiHadamard Wells.PhaseHalfTurn
open Wells.SphericalObserver Wells.CompletedReadout
noncomputable section
namespace Wells.FullView

def vec (a b c : ℝ) : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a,b,c]

private theorem vec_congr {a b c d e f : ℝ} (ha : a=d) (hb : b=e) (hc : c=f) :
    vec a b c=vec d e f := by rw [ha,hb,hc]

theorem dot_vec (a b c d e f : ℝ) :
    inner (𝕜 := ℝ) (vec a b c) (vec d e f) = a*d + b*e + c*f := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv,real_inner_comm]
  ring

/-- Finite chart for the relative complex amplitude F/F'. -/
def chart (w : ℂ) : Space :=
  vec ((normSq w-1)/(1+normSq w)) (2*w.im/(1+normSq w)) (2*w.re/(1+normSq w))

theorem chart_unit (w : ℂ) : ‖chart w‖=1 := by
  have hd : 1+normSq w≠0 := by linarith [normSq_nonneg w]
  have hu : inner (𝕜 := ℝ) (chart w) (chart w)=1 := by
    rw [chart,dot_vec]
    field_simp [hd]
    simp only [normSq_apply]
    ring
  rw [real_inner_self_eq_norm_sq] at hu
  nlinarith [norm_nonneg (chart w)]

/-- At a multiple zero, chart(0) gives the continuously reduced value. The
single case F' = 0, F ≠ 0 is the other pole of the finite chart. -/
def stateOf (f g : ℂ) : Space :=
  if g=0 ∧ f≠0 then vec 1 0 0 else chart (f/g)
def state (q : ℂ) := stateOf (centeredXi q) (deriv centeredXi q)

theorem state_unit (q : ℂ) : ‖state q‖=1 := by
  unfold state stateOf
  split
  · have he := dot_vec 1 0 0 1 0 0
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (vec 1 0 0)]
  · exact chart_unit _

def poles (a b : ℂ) : Space :=
  let t := normSq a+normSq b
  vec (2*(a*conj b).re/t) (-2*(a*conj b).im/t) ((normSq a-normSq b)/t)

private theorem poles_scale (a b k : ℂ) (hk : k≠0) :
    poles (k*a) (k*b)=poles a b := by
  have h := (normSq_pos.mpr hk).ne'
  have hc : k*a*conj (k*b)=(normSq k:ℂ)*(a*conj b) := by rw [map_mul,←mul_conj];ring
  unfold poles
  rw [hc,re_ofReal_mul,im_ofReal_mul,normSq_mul,normSq_mul,←mul_add,←mul_sub]
  rw [show 2*(normSq k*(a*conj b).re)=normSq k*(2*(a*conj b).re) by ring,
    show -2*(normSq k*(a*conj b).im)=normSq k*(-2*(a*conj b).im) by ring]
  simp only [mul_div_mul_left _ _ h]

private theorem chart_poles (w : ℂ) : poles (w+1) (w-1)=chart w := by
  have ht : normSq (w+1)+normSq (w-1) = 2*(1+normSq w) := by
    simp only [normSq_apply,add_re,add_im,sub_re,sub_im,one_re,one_im];ring
  have hd : 1+normSq w≠0 := by linarith [normSq_nonneg w]
  unfold poles chart
  rw [ht]
  apply vec_congr
  all_goals
    field_simp [hd]
    simp only [normSq_apply,mul_re,mul_im,conj_re,conj_im,add_re,add_im,sub_re,sub_im,one_re,one_im]
    ring

theorem from_completed_pair (f g : ℂ) (h : f≠0 ∨ g≠0) :
    stateOf f g = poles (f+g) (f-g) := by
  by_cases hg : g=0
  · subst g
    have hf := h.resolve_right (by simp)
    have hn := (normSq_pos.mpr hf).ne'
    simp [stateOf,hf,poles,mul_conj]
    apply congrArg (fun x : ℝ => vec x 0 0)
    field_simp [hn] <;> ring
  · have h₁ : f+g = g*(f/g+1) := by field_simp
    have h₂ : f-g = g*(f/g-1) := by field_simp
    simp only [stateOf,hg,false_and,if_false]
    rw [h₁,h₂,poles_scale _ _ _ hg,chart_poles]

theorem state_at_zero (p : Zero) : state p.1=vec (-1) 0 0 := by
  simp [state,stateOf,p.2,chart]

def observe (n P : Space) : ℝ := inner (𝕜 := ℝ) n P

theorem rotate_together (R : Space ≃ₗᵢ[ℝ] Space) (n P : Space) :
    observe (R n) (R P)=observe n P := R.inner_map_map n P

theorem all_orientations_determine (P Q : Space) :
    (∀ n : Sphere, observe n.val P=observe n.val Q) ↔ P=Q := by
  constructor
  · intro h
    by_contra hn
    let v := P-Q
    have hv : v≠0 := sub_ne_zero.mpr hn
    have hN : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    let n : Sphere := ⟨‖v‖⁻¹ • v, by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hN]⟩
    have e := h n
    change inner (𝕜 := ℝ) (‖v‖⁻¹ • v) P = inner (𝕜 := ℝ) (‖v‖⁻¹ • v) Q at e
    rw [real_inner_smul_left,real_inner_smul_left] at e
    have e' := mul_left_cancel₀ (inv_ne_zero hN) e
    have H : inner (𝕜 := ℝ) v v=0 := by change inner (𝕜 := ℝ) v (P-Q)=0;rw [inner_sub_right,e',sub_self]
    exact hv (inner_self_eq_zero.mp H)
  · rintro rfl n; rfl

/-- Three orthogonal readings recover the full unit budget. -/
theorem sum_three_squares (q : ℂ) :
    observe (vec 1 0 0) (state q)^2 + observe (vec 0 1 0) (state q)^2 +
    observe (vec 0 0 1) (state q)^2 = 1 := by
  have H := (real_inner_self_eq_norm_sq (state q)).trans (by rw [state_unit] : ‖state q‖^2=(1:ℝ)^2)
  rw [one_pow] at H
  generalize state q=P at H ⊢
  let a := (EuclideanSpace.equiv (Fin 3) ℝ) P
  have he : P=vec (a 0) (a 1) (a 2) := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    ext i
    fin_cases i <;> rfl
  rw [he] at H ⊢
  simp only [observe,dot_vec] at H ⊢
  nlinarith only [H]

/-- The manuscript's canceled chart for any zero of positive finite order. -/
theorem analytic_local_chart_of_factor {F B : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hm : 0 < m) (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^m * B z) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w p ∧ w p = 0 ∧ HasDerivAt w (1/(m:ℂ)) p ∧
      (fun z => stateOf (F z) (deriv F z)) =ᶠ[𝓝 p] fun z => chart (w z) := by
  cases hn : m with
  | zero => omega
  | succ n =>
    rw [hn] at hf
    let a (z : ℂ) := (z-p)*B z
    let d (z : ℂ) := (n+1:ℂ)*B z+(z-p)*deriv B z
    have hd : d p ≠ 0 := by
      simp only [d,sub_self,zero_mul,add_zero]
      exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hb
    have hs := (hasDerivAt_id p).sub_const p
    have ha := hs.mul hB.differentiableAt.hasDerivAt
    have hd' := (hB.differentiableAt.hasDerivAt.const_mul (n+1:ℂ)).add
      (hs.mul hB.deriv.differentiableAt.hasDerivAt)
    have hdn : ContinuousAt d p := hd'.continuousAt
    have Hsub : AnalyticAt ℂ (fun z : ℂ => z-p) p := analyticAt_id.sub analyticAt_const
    have Ha : AnalyticAt ℂ a p := Hsub.mul hB
    have Hd : AnalyticAt ℂ d p := (analyticAt_const.mul hB).add (Hsub.mul hB.deriv)
    refine ⟨fun z => a z/d z,Ha.div Hd hd,by simp [a],?_,?_⟩
    · have hquot := ha.div hd' hd
      change HasDerivAt (fun z => a z / d z) _ p at hquot
      convert hquot using 1
      simp only [Pi.add_apply, Pi.mul_apply, id_eq,sub_self,zero_mul,one_mul,
        add_zero,zero_add,sub_zero,Nat.cast_succ]
      field_simp [hb,show (n+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;> ring
    · filter_upwards [factored_values hB hf, hdn.eventually_ne hd] with z h hdz
      by_cases hz : z=p
      · subst z
        have hzero : F p = 0 := by simpa using hf.self_of_nhds
        simp [stateOf, hzero, a]
      · have hk : (z-p)^n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
        have hg : deriv F z ≠ 0 := by rw [h.2]; exact mul_ne_zero hk hdz
        unfold stateOf
        rw [if_neg (fun e => hg e.1),h.1,h.2,mul_div_mul_left _ _ hk]

/-- A smooth finite chart at every completed zero, after canceling the common
analytic factor. It remains valid at a zero of arbitrary multiplicity. -/
theorem analytic_local_chart (p : Zero) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w p.1 ∧ w p.1=0 ∧ HasDerivAt w (1/(multiplicity p:ℂ)) p.1 ∧
      state =ᶠ[𝓝 p.1] fun z => chart (w z) := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  exact analytic_local_chart_of_factor (mult_pos p) hB hb hf

private theorem chart_trace {w : ℝ → ℂ} {d : ℂ} (hw : HasDerivAt w d 0) (hw0 : w 0=0)
    (a b c : ℝ) :
    HasDerivAt (fun t => observe (vec a b c) (chart (w t))) (2*(b*d.im+c*d.re)) 0 := by
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  change HasDerivAt (fun t => (w t).re) d.re 0 at hr
  change HasDerivAt (fun t => (w t).im) d.im 0 at hi
  have hn : HasDerivAt (fun t => normSq (w t)) 0 0 := by
    have h := (hr.mul hr).add (hi.mul hi)
    change HasDerivAt (fun t => (w t).re * (w t).re + (w t).im * (w t).im) _ 0 at h
    simpa only [normSq_apply,hw0,zero_re,zero_im,zero_mul,mul_zero,add_zero] using h
  have den := hn.const_add 1
  have hden : 1+normSq (w 0)≠0 := by simp [hw0]
  have H := ((((hn.sub_const 1).div den hden).const_mul a).add
    (((hi.const_mul 2).div den hden).const_mul b)).add (((hr.const_mul 2).div den hden).const_mul c)
  simp only [observe,chart,dot_vec]
  convert H using 1
  simp [hw0]
  ring

/-- The differential of the reduced two-amplitude state at a finite zero of F. -/
theorem projected_velocity_of_factor {F B : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hm : 0 < m) (hB : AnalyticAt ℂ B p) (hb : B p ≠ 0)
    (hf : F =ᶠ[𝓝 p] fun z => (z-p)^m * B z) (v : ℂ) (a b c : ℝ) :
    HasDerivAt (fun h : ℝ => observe (vec a b c)
      (stateOf (F (p+h*v)) (deriv F (p+h*v)))) (2*(b*v.im+c*v.re)/(m:ℝ)) 0 := by
  obtain ⟨w,_,hw0,hd,hstate⟩ := analytic_local_chart_of_factor hm hB hb hf
  let z (h : ℝ) := p+(h:ℂ)*v
  have hz : HasDerivAt z v 0 := by
    simpa [z] using ((ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v).const_add p
  have hzc : HasDerivAt (fun h : ℂ => p+h*v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const v).const_add p
  have hd0 : HasDerivAt w (1/(m:ℂ)) (p+(0:ℂ)*v) := by simpa using hd
  have hw := (hd0.comp (0:ℂ) hzc).comp_ofReal
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, stateOf (F (z t)) (deriv F (z t))=chart (w (z t)) := by
    apply (show Tendsto z (𝓝 0) (𝓝 p) by simpa [z] using hz.continuousAt.tendsto).eventually hstate
  have hw' : HasDerivAt (fun h : ℝ => w (z h)) (1/(m:ℂ)*v) 0 := by simpa [z] using hw
  have H := chart_trace hw' (by simp [z,hw0]) a b c
  have he : 2*(b*(1/(m:ℂ)*v).im + c*(1/(m:ℂ)*v).re) =
      2*(b*v.im+c*v.re)/(m:ℝ) := by
    rw [show (1/(m:ℂ)) = ((1/(m:ℝ):ℝ):ℂ) by push_cast;rfl,
      re_ofReal_mul,im_ofReal_mul]
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  exact hloc.mono fun t ht => congrArg (observe (vec a b c)) ht

/-- The differential as seen by an arbitrary observer with fixed axes. -/
theorem projected_velocity (p : Zero) (v : ℂ) (a b c : ℝ) :
    HasDerivAt (fun h : ℝ => observe (vec a b c) (state (p.1+h*v)))
      (2*(b*v.im+c*v.re)/(multiplicity p:ℝ)) 0 := by
  obtain ⟨B,hB,hb,hf⟩ := local_factor p
  exact projected_velocity_of_factor (mult_pos p) hB hb hf v a b c

def velocity (p : Zero) (v : ℂ) : Space :=
  vec 0 (2*v.im/(multiplicity p:ℝ)) (2*v.re/(multiplicity p:ℝ))

theorem radial_speed_sq (p : Zero) :
    ‖velocity p p.1‖^2=4*normSq p.1/(multiplicity p:ℝ)^2 := by
  rw [←real_inner_self_eq_norm_sq,velocity,dot_vec,normSq_apply]
  ring

theorem radial_speed_nonzero (p : Zero) : velocity p p.1≠0 := by
  have hp : p.1 ≠ 0 := by
    intro h; exact Wells.XiReflection.centeredXi_real_ne_zero 0 (by simpa [h] using p.2)
  have hm : (0:ℝ) < multiplicity p := by exact_mod_cast mult_pos p
  have hpos : 0<4*normSq p.1/(multiplicity p:ℝ)^2 := by have := normSq_pos.mpr hp; positivity
  intro he
  rw [←radial_speed_sq,he,norm_zero] at hpos
  norm_num at hpos


private theorem as_vec (P : Space) : P=vec (P 0) (P 1) (P 2) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  fin_cases i <;> rfl

private theorem axes (P : Space) :
    observe (vec 1 0 0) P=P 0 ∧ observe (vec 0 1 0) P=P 1 ∧ observe (vec 0 0 1) P=P 2 := by
  obtain ⟨a,b,c,he⟩ : ∃ a b c, P=vec a b c := ⟨_,_,_,as_vec P⟩
  subst P
  simp only [observe,dot_vec]
  simp [vec,EuclideanSpace.equiv]

/-- The vector derivative in the fixed frame, recovered from the three measured components. -/
theorem full_velocity (p : Zero) (v : ℂ) :
    HasDerivAt (fun h : ℝ => state (p.1+h*v)) (velocity p v) 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have d : HasDerivAt (fun h : ℝ => e (state (p.1+h*v))) (e (velocity p v)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · have h := projected_velocity p v 1 0 0
      simp_rw [fun P => (axes P).1] at h
      simpa [e,velocity,vec] using h
    · have h := projected_velocity p v 0 1 0
      simp_rw [fun P => (axes P).2.1] at h
      simpa [e,velocity,vec] using h
    · have h := projected_velocity p v 0 0 1
      simp_rw [fun P => (axes P).2.2] at h
      simpa [e,velocity,vec] using h
  simpa [e,Function.comp_def] using e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d

theorem critical_transverse (p : Zero) (hx : p.1.re=0) :
    observe (vec 0 0 1) (velocity p p.1)=0 ∧
    observe (vec 0 1 0) (velocity p p.1)=2*p.1.im/(multiplicity p:ℝ) ∧
    observe (vec 0 1 0) (velocity p p.1)≠0 := by
  have hy : p.1.im ≠ 0 := by
    intro h
    have eq : p.1=(p.1.re:ℂ) := Complex.ext (by simp) (by simpa using h)
    exact Wells.XiReflection.centeredXi_real_ne_zero p.1.re (eq ▸ p.2)
  have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
  simp only [observe,velocity,dot_vec]
  simp [hx,hy,hm]

theorem moving_frame_reading (p : Zero) (v : ℂ) (a b c : ℝ)
    (R : ℝ → Space ≃ₗᵢ[ℝ] Space) :
    HasDerivAt (fun h : ℝ => observe (R h (vec a b c)) (R h (state (p.1+h*v))))
    (2*(b*v.im+c*v.re)/(multiplicity p:ℝ)) 0 := by
  simpa only [rotate_together] using projected_velocity p v a b c

/-- Average over both orientations of each of the three observer axes. -/
def signs (f : ℝ → ℝ) : ℝ := (f 1+f (-1))/2
def eight (f : ℝ → ℝ → ℝ → ℝ) : ℝ := signs fun i => signs fun j => signs fun k => f i j k
def diagonalReading (a b c i j k : ℝ) : ℝ := (3:ℝ)⁻¹.sqrt*(i*a+j*b+k*c)

theorem eight_orientations (a b c : ℝ) :
    eight (diagonalReading a b c)=0 ∧
    eight (fun i j k => (diagonalReading a b c i j k)^2)=(a^2+b^2+c^2)/3 := by
  have H : ∀ l : ℝ, eight (fun i j k => (l*(i*a+j*b+k*c))^2)=l^2*(a^2+b^2+c^2) := by
    intro l
    unfold eight signs
    ring
  constructor
  · unfold eight signs diagonalReading
    ring
  · unfold diagonalReading
    rw [H,Real.sq_sqrt (by positivity)]
    ring

/-- Equal Pascal path multiplicities with a direction assigned to each gate. -/
def gateMean (g : List Space) (s : Space) (f : Space → ℝ) : ℝ :=
  match g with
  | [] => f s
  | v::vs => (gateMean vs (s+v) f+gateMean vs (s-v) f)/2

theorem gate_signed_mean (g : List Space) (s n : Space) :
    gateMean g s (observe n)=observe n s := by
  induction g generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [gateMean,ih,observe,inner_add_right,inner_sub_right]
    ring

theorem gate_second_moment (g : List Space) (s n : Space) :
    gateMean g s (fun x => (observe n x)^2) =
      (observe n s)^2+(g.map fun v => (observe n v)^2).sum := by
  induction g generalizing s with
  | nil => simp [gateMean]
  | cons v vs ih =>
    rw [gateMean,ih (s+v),ih (s-v)]
    simp only [List.map_cons,List.sum_cons,observe,inner_add_right,inner_sub_right]
    ring

/-- Equation (31a)'s signed factor recovered from both radial components. -/
theorem reflection_from_velocity (p : Zero) :
    (p.1^2).im = (multiplicity p:ℝ)^2/2 *
      observe (vec 0 1 0) (velocity p p.1) * observe (vec 0 0 1) (velocity p p.1) := by
  have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
  simp only [velocity,observe,dot_vec,pow_two,Complex.mul_im]
  field_simp [hm] <;> ring

/-- Vanishing longitudinal velocity at every actual zero is equivalent to RH. -/
theorem longitudinal_stationarity_iff_RH :
    (∀ p : Zero, observe (vec 0 0 1) (velocity p p.1)=0) ↔ RiemannHypothesis := by
  rw [← Wells.Current.xi_confinement_iff_RH]
  constructor
  · intro hv q hq
    let p : Zero := ⟨q,hq⟩
    have h := hv p
    have hm : (multiplicity p:ℝ)≠0 := by exact_mod_cast (mult_pos p).ne'
    simpa only [observe,velocity,dot_vec,zero_mul,zero_add,one_mul,div_eq_zero_iff,hm,
      or_false,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using h
  · intro hr p
    simp only [observe,velocity,dot_vec,hr p.1 p.2,zero_mul,zero_add,mul_zero,zero_div]

end Wells.FullView
end

#print axioms Wells.FullView.chart_unit
#print axioms Wells.FullView.state_unit
#print axioms Wells.FullView.from_completed_pair
#print axioms Wells.FullView.state_at_zero
#print axioms Wells.FullView.rotate_together
#print axioms Wells.FullView.all_orientations_determine
#print axioms Wells.FullView.sum_three_squares
#print axioms Wells.FullView.projected_velocity
#print axioms Wells.FullView.radial_speed_sq
#print axioms Wells.FullView.radial_speed_nonzero
#print axioms Wells.FullView.full_velocity
#print axioms Wells.FullView.critical_transverse
#print axioms Wells.FullView.moving_frame_reading
#print axioms Wells.FullView.eight_orientations
#print axioms Wells.FullView.gate_signed_mean
#print axioms Wells.FullView.gate_second_moment
#print axioms Wells.FullView.reflection_from_velocity
#print axioms Wells.FullView.longitudinal_stationarity_iff_RH

#print axioms Wells.FullView.analytic_local_chart
