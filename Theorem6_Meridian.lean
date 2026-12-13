module

public import Mathlib
public import Theorem6_FullView

@[expose] public section

/-! # The fixed Y = 0 meridian of the completed pair
Here Y is a sphere coordinate. The complex argument q has coordinates Re q, Im q.
The angle describes an entire semicircle on the sphere. A local inverse of the
reduced analytic quotient provides its lift near each zero. -/
open Complex Filter Set
open scoped Topology ComplexConjugate
open Wells.Current Wells.XiHadamard Wells.SphericalObserver Wells.FullView

noncomputable section
namespace Wells.Meridian

/-- Fixed meridian, parametrized by the real stereographic coordinate t. -/
def sweep (t : ℝ) : Space := vec ((t^2-1)/(1+t^2)) 0 (2*t/(1+t^2))

theorem real_chart (t : ℝ) : chart (t:ℂ)=sweep t := by
  simp [chart,sweep,Complex.normSq_apply,pow_two]

theorem zero_normal_iff (w : ℂ) : chart w 1=0 ↔ w.im=0 := by
  change 2*w.im/(1+normSq w)=0 ↔ _
  have hp : 1+normSq w ≠ 0 := by linarith [normSq_nonneg w]
  simp [hp]

theorem sweep_coordinates (t : ℝ) :
    (sweep t) 1=0 ∧ (sweep t) 2=2*t/(1+t^2) := ⟨rfl,rfl⟩

/-- The normal coordinate remains zero over a neighborhood, including at multiple zeros.
The inverse maps real t to the actual analytic input of the completed xi state. -/
theorem local_sweep (p : Zero) :
    ∃ q : ℝ → ℂ, q 0=p.1 ∧ HasDerivAt q (multiplicity p:ℂ) 0 ∧
      ∀ᶠ t in 𝓝 0, state (q t)=sweep t := by
  obtain ⟨w,ha,hw0,hd,hstate⟩ := analytic_local_chart p
  obtain ⟨series,hseries⟩ := ha
  have hstrict := hseries.hasStrictDerivAt
  rw [hstrict.hasDerivAt.unique hd] at hstrict
  have hn : (1/(multiplicity p:ℂ))≠0 :=
    one_div_ne_zero (by exact_mod_cast (mult_pos p).ne')
  let invF := hstrict.localInverse w _ p.1 hn
  have hi := hstrict.hasStrictFDerivAt_equiv hn
  have h0 : invF 0=p.1 := by simpa only [hw0] using (show invF (w p.1)=p.1 from hi.localInverse_apply_image)
  have hdI : HasDerivAt invF (multiplicity p:ℂ) 0 := by
    simpa [invF,hw0] using (hstrict.to_localInverse hn).hasDerivAt
  have he : ∀ᶠ u in 𝓝 (0:ℂ), w (invF u)=u := by
    simpa only [hw0] using (show ∀ᶠ u in 𝓝 (w p.1), w (invF u)=u from hi.eventually_right_inverse)
  have ht : Tendsto invF (𝓝 0) (𝓝 p.1) := by simpa [h0] using hdI.continuousAt.tendsto
  have hreal : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by simpa using continuous_ofReal.tendsto (0:ℝ)
  refine ⟨fun t => invF (t:ℂ),by simpa using h0,hdI.comp_ofReal,?_⟩
  filter_upwards [(ht.comp hreal).eventually hstate,hreal.eventually he] with t hs hw
  exact hs.trans ((congrArg chart hw).trans (real_chart t))

/-- On the analytic critical line the completed longitudinal coordinate vanishes. -/
theorem critical_line_longitudinal (q : ℂ) (hx : q.re=0) : state q 2=0 := by
  by_cases h : centeredXi q≠0 ∨ deriv centeredXi q≠0
  · change stateOf _ _ 2=0
    rw [from_completed_pair _ _ h]
    change (normSq (centeredXi q+deriv centeredXi q)-normSq (centeredXi q-deriv centeredXi q))/_=0
    rw [Wells.RadialReturn.critical_line_equal_energies _ hx,sub_self,zero_div]
  · have hf : centeredXi q=0 := by by_contra hh; exact h (Or.inl hh)
    let p : Zero := ⟨q,hf⟩
    exact show state p.1 2=0 by rw [state_at_zero]; rfl

theorem moving_sweep_input (t : ℝ) (ht : t≠0) (q : ℂ) (hq : state q=sweep t) :
    q.re≠0 := by
  intro hx
  have z := critical_line_longitudinal q hx
  rw [hq,(sweep_coordinates t).2] at z
  exact (div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)) z

/-- The same geometrical half-turn in angular coordinates. -/
def arc (θ : ℝ) := vec (-Real.cos θ) 0 (Real.sin θ)

theorem half_turn : arc 0=vec (-1) 0 0 ∧ arc (Real.pi/2)=vec 0 0 1 ∧ arc Real.pi=vec 1 0 0 := by
  simp [arc]

theorem arc_from_real_chart (u : ℝ) (hc : Real.cos u≠0) :
    sweep (Real.tan u)=arc (2*u) := by
  unfold sweep arc
  rw [Real.tan_eq_sin_div_cos,Real.sin_two_mul,Real.cos_two_mul]
  have h := Real.sin_sq_add_cos_sq u
  have divId : 1+(Real.sin u/Real.cos u)^2=1/Real.cos u^2 := by
    field_simp [hc] <;> nlinarith only [h]
  rw [divId]
  have H (a b c d : ℝ) (h₁ : a=c) (h₂ : b=d) : vec a 0 b=vec c 0 d := by rw [h₁,h₂]
  apply H
  · field_simp [hc] <;> nlinarith only [h]
  · field_simp [hc] <;> ring

theorem both_directions (θ : ℝ) :
    arc θ 1=0 ∧ arc (-θ) 1=0 ∧ arc (-θ) 0=arc θ 0 ∧ arc (-θ) 2 = -(arc θ 2) := by
  change 0=0 ∧ 0=0 ∧ -Real.cos (-θ) = -Real.cos θ ∧ Real.sin (-θ) = -Real.sin θ
  simp

theorem arc_unit (θ : ℝ) : ‖arc θ‖=1 := by
  have H : inner (𝕜 := ℝ) (arc θ) (arc θ)=1 := by
    rw [arc, Wells.FullView.dot_vec]
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith [norm_nonneg (arc θ)]

/-- Section 6's projected analytic point stays fixed over the angular sweep. -/
theorem projected_sweep (y : ℝ) (z t : Real.Angle) :
    Wells.OrientedSweep.project y (z+t) = 1/2+(y:ℂ)*I ∧
    Wells.OrientedSweep.project y (z-t) = 1/2+(y:ℂ)*I ∧
    state ((Wells.OrientedSweep.project y (z+t))-1/2) 2=0 ∧
    state ((Wells.OrientedSweep.project y (z-t))-1/2) 2=0 := by
  have hx : ((y:ℂ)*I).re=0 := by simp
  simp only [Wells.OrientedSweep.project,add_sub_cancel_left,critical_line_longitudinal _ hx,and_self]

/-- The observer rotates in the fixed meridian while posing the same completed zero to the detector. -/
theorem observer_reading (p : Zero) (θ : ℝ) :
    observe (arc θ) (state p.1)=Real.cos θ := by
  rw [state_at_zero]
  simp [observe,arc,vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv]


/-- Full observer traces at the balanced state coincide for any two completed zeros. -/
theorem zero_observer_traces (p r : Zero) (θ : ℝ) :
    observe (arc θ) (state p.1)=observe (arc θ) (state r.1) := by
  rw [observer_reading,observer_reading]

/-- A non-midpoint sample on the real chart is a nonzero value of xi. -/
theorem moving_sweep_nonzero (t : ℝ) (ht : t≠0) (q : ℂ) (hq : state q=sweep t) :
    centeredXi q≠0 := by
  intro h
  let p : Zero := ⟨q,h⟩
  have he : state q=vec (-1) 0 0 := state_at_zero p
  have hz : state q 2=0 := by rw [he]; rfl
  rw [hq,(sweep_coordinates t).2] at hz
  exact (div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)) hz

/-- The analytic image of the constrained 180-degree observer sweep. -/
theorem half_turn_image (s : ℂ) :
    (∃ y θ : ℝ, θ ∈ Icc 0 Real.pi ∧ arc θ 1=0 ∧
      Wells.OrientedSweep.project y (θ : Real.Angle)=s) ↔ s.re=1/2 := by
  constructor
  · rintro ⟨y,θ,_,_,he⟩
    exact (Wells.OrientedSweep.projects_iff s).mp ⟨y,_,he⟩
  · intro hs
    obtain ⟨y,z,he⟩ := (Wells.OrientedSweep.projects_iff s).mpr hs
    exact ⟨y,0,⟨le_rfl,Real.pi_pos.le⟩,rfl,he⟩

/-- A continuous unwrapped angle making at least one net turn traverses every
angular direction. Its speed and starting direction are unrestricted. -/
theorem full_turn_reaches (angle : ℝ → ℝ) (hc : ContinuousOn angle (Icc 0 1))
    (hw : angle 0 + 2*Real.pi ≤ angle 1 ∨ angle 1 + 2*Real.pi ≤ angle 0)
    (target : ℝ) : ∃ t ∈ Icc (0:ℝ) 1, arc (angle t)=arc target := by
  have hd : 0<2*Real.pi := by positivity
  have locate (a : ℝ) : ∃ k : ℤ, target+k*(2*Real.pi) ∈ Icc a (a+2*Real.pi) := by
    let k : ℤ := ⌈(a-target)/(2*Real.pi)⌉
    have h₁ := (div_le_iff₀ hd).mp (Int.le_ceil ((a-target)/(2*Real.pi)))
    have h₂ : (k:ℝ)-1 < (a-target)/(2*Real.pi) := by
      dsimp [k]
      linarith only [Int.ceil_lt_add_one ((a-target)/(2*Real.pi))]
    have h₃ := (lt_div_iff₀ hd).mp h₂
    exact ⟨k,by dsimp [k] at *; constructor <;> linarith⟩
  have hits : ∃ k : ℤ, ∃ t ∈ Icc (0:ℝ) 1, angle t=target+k*(2*Real.pi) := by
    rcases hw with hp | hn
    · obtain ⟨k,hl,hu⟩ := locate (angle 0)
      exact ⟨k, intermediate_value_Icc (by norm_num) hc ⟨hl,hu.trans hp⟩⟩
    · obtain ⟨k,hl,hu⟩ := locate (angle 1)
      exact ⟨k, intermediate_value_Icc' (by norm_num) hc ⟨hl,hu.trans hn⟩⟩
  obtain ⟨k,t,ht,he⟩ := hits
  exact ⟨t,ht,by rw [he]; simp [arc,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]⟩

/-- Every actual zero has the balanced state. A full turn necessarily visits it
and also visits the perpendicular direction with zero signed observer reading. -/
theorem every_zero_state_reached (p : Zero) (angle : ℝ → ℝ)
    (hc : ContinuousOn angle (Icc 0 1))
    (hw : angle 0 + 2*Real.pi ≤ angle 1 ∨ angle 1 + 2*Real.pi ≤ angle 0) :
    (∃ t ∈ Icc (0:ℝ) 1, arc (angle t)=state p.1) ∧
    (∃ t ∈ Icc (0:ℝ) 1, observe (arc (angle t)) (state p.1)=0) := by
  obtain ⟨a,ha,he⟩ := full_turn_reaches angle hc hw 0
  obtain ⟨b,hb,hf⟩ := full_turn_reaches angle hc hw (Real.pi/2)
  exact ⟨⟨a,ha,he.trans (half_turn.1.trans (state_at_zero p).symm)⟩,
    ⟨b,hb,by rw [hf,observer_reading,Real.cos_pi_div_two]⟩⟩

/-- The magnitude of the first nonconstant Pascal--Hasse mode and the height
together distinguish every complex input. -/
def rowRecord (q : ℂ) : ℝ × ℝ := (q.im,normSq (Wells.RadialReturn.rowSignal q))

theorem row_record_injective : Function.Injective rowRecord := by
  intro p q h
  have hI := congrArg Prod.fst h
  have hR := congrArg Prod.snd h
  change normSq (Wells.RadialReturn.rowSignal p)=normSq (Wells.RadialReturn.rowSignal q) at hR
  rw [Wells.RadialReturn.row_signal_power,Wells.RadialReturn.row_signal_power,
    Real.rpow_right_inj (by norm_num) (by norm_num)] at hR
  exact Complex.ext (by linarith) hI

/-- A full turn at the zero's height matches its analytic input precisely when
it matches the independently retained first-row power there. -/
theorem full_turn_row_match (q : ℂ) (θ : ℝ) :
    let actual := Wells.OrientedSweep.project q.im (θ : Real.Angle)-1/2
    (rowRecord actual=rowRecord q ↔ actual=q) ∧
      (rowRecord actual=rowRecord q ↔ q.re=0) := by
  dsimp only
  have he : ∀ u v : ℂ, rowRecord u=rowRecord v ↔ u=v :=
    fun u v => row_record_injective.eq_iff
  rw [he]
  simp only [Wells.OrientedSweep.project,add_sub_cancel_left,iff_self,true_and]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simpa using hr.symm
  · intro h
    exact Complex.ext (by simp [h]) (by simp)

theorem row_match_all_zeros_iff_RH :
    (∀ p : Zero, ∃ θ ∈ Icc (0:ℝ) (2*Real.pi),
      rowRecord (Wells.OrientedSweep.project p.1.im (θ : Real.Angle)-1/2)=rowRecord p.1)
      ↔ RiemannHypothesis := by
  rw [← xi_confinement_iff_RH]
  constructor
  · intro h q hq
    obtain ⟨θ,_,he⟩ := h ⟨q,hq⟩
    exact (full_turn_row_match q θ).2.mp he
  · intro h p
    exact ⟨0,⟨le_rfl,by positivity⟩,(full_turn_row_match p.1 0).2.mpr (h _ p.2)⟩

/-- In the projected critical slice the quadrature direction reads zero at
every height; the completed function is nonzero throughout |height| ≤ 6. -/
theorem zero_readout_at_nonzero_heights (y : ℝ) (hy : |y|≤6) :
    observe (arc (Real.pi/2)) (state ((y:ℂ)*I))=0 ∧ centeredXi ((y:ℂ)*I)≠0 := by
  constructor
  · rw [half_turn.2.1]
    change inner (𝕜 := ℝ) (vec 0 0 1) (state ((y:ℂ)*I))=0
    have h := critical_line_longitudinal ((y:ℂ)*I) (by simp)
    simpa [vec,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.equiv] using h
  · apply Wells.XiReflection.xi_ne_zero_of_height_six
    · norm_num [mem_Icc,Complex.add_re,Complex.div_ofNat_re]
    · simpa [Complex.add_im,Complex.div_ofNat_im] using hy


/-- At a specified analytic input the complete balanced pole detects precisely
a zero, including a common zero of the unreduced amplitudes. -/
theorem balanced_state_iff_zero (q : ℂ) : state q=arc 0 ↔ centeredXi q=0 := by
  constructor
  · intro he
    have hx := congrArg (fun P : Space => P 0) (he.trans half_turn.1)
    change stateOf (centeredXi q) (deriv centeredXi q) 0 = -1 at hx
    by_cases hg : deriv centeredXi q=0
    · by_contra hf
      simp only [stateOf,hg,hf,ne_eq,not_false_eq_true,and_self,if_true] at hx
      change (1:ℝ)= -1 at hx
      norm_num at hx
    · simp only [stateOf,hg,false_and,if_false] at hx
      let w := centeredXi q/deriv centeredXi q
      change (normSq w-1)/(1+normSq w) = -1 at hx
      have hpos : 0<1+normSq w := by linarith [normSq_nonneg w]
      have hn := (div_eq_iff hpos.ne').mp hx
      have hw : w=0 := normSq_eq_zero.mp (by linarith)
      exact (div_eq_zero_iff.mp hw).resolve_right hg
  · intro h
    exact (state_at_zero (⟨q,h⟩ : Zero)).trans half_turn.1.symm

/-- The analytic value corresponding to the projected input at the given
height must itself vanish to reproduce a zero's entire balanced state. -/
theorem projected_balanced_iff (p : Zero) (θ : ℝ) :
    state (Wells.OrientedSweep.project p.1.im (θ : Real.Angle)-1/2)=state p.1 ↔
      centeredXi ((p.1.im:ℂ)*I)=0 := by
  rw [state_at_zero,←half_turn.1]
  simpa only [Wells.OrientedSweep.project,add_sub_cancel_left] using
    balanced_state_iff_zero ((p.1.im:ℂ)*I)

end Wells.Meridian
end

#print axioms Wells.Meridian.real_chart
#print axioms Wells.Meridian.zero_normal_iff
#print axioms Wells.Meridian.sweep_coordinates
#print axioms Wells.Meridian.local_sweep
#print axioms Wells.Meridian.critical_line_longitudinal
#print axioms Wells.Meridian.moving_sweep_input
#print axioms Wells.Meridian.half_turn
#print axioms Wells.Meridian.arc_from_real_chart
#print axioms Wells.Meridian.both_directions
#print axioms Wells.Meridian.arc_unit
#print axioms Wells.Meridian.projected_sweep
#print axioms Wells.Meridian.observer_reading
#print axioms Wells.Meridian.zero_observer_traces
#print axioms Wells.Meridian.moving_sweep_nonzero
#print axioms Wells.Meridian.half_turn_image

#print axioms Wells.Meridian.full_turn_reaches
#print axioms Wells.Meridian.every_zero_state_reached
#print axioms Wells.Meridian.row_record_injective
#print axioms Wells.Meridian.full_turn_row_match
#print axioms Wells.Meridian.row_match_all_zeros_iff_RH
#print axioms Wells.Meridian.zero_readout_at_nonzero_heights

#print axioms Wells.Meridian.balanced_state_iff_zero
#print axioms Wells.Meridian.projected_balanced_iff
