module

public import Mathlib
public import Theorem6_OrientedSweep

@[expose] public section

/-! # The two observer orientations on the phase sphere
The sphere records the side of the chosen pole. Agreement with the sign of
the real displacement is the chart convention. No law relating spherical
latitude to the size of that displacement is assumed.
-/

open Complex
open scoped RealInnerProductSpace ComplexConjugate
open Wells.Current Wells.XiHadamard Wells.OrientedSweep

noncomputable section
namespace Wells.SphericalObserver

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := {p : Space // ‖p‖ = 1}

def opposite (p : Sphere) : Sphere := ⟨-p.1, by simp [p.2]⟩
def side (n p : Sphere) : ℝ := Real.sign (inner (𝕜 := ℝ) n.val p.val)
def rotate (R : Space ≃ₗᵢ[ℝ] Space) (p : Sphere) : Sphere := ⟨R p.val, by simp [p.2]⟩

theorem side_at_pole (n : Sphere) : side n n = 1 := by
  rw [side,real_inner_self_eq_norm_sq,n.2]
  norm_num

theorem opposite_side (n p : Sphere) : side (opposite n) p = -side n p := by
  simp [side,opposite,inner_neg_left,Real.sign_neg]

theorem rotated_side (R : Space ≃ₗᵢ[ℝ] Space) (n p : Sphere) :
    side (rotate R n) (rotate R p) = side n p := by
  simp only [side,rotate,R.inner_map_map]

/-- The mirror across the critical meridian at the original observation height. -/
def mirror (q : ℂ) := -conj q

theorem mirror_coordinates (q : ℂ) : (mirror q).re = -q.re ∧ (mirror q).im = q.im := by
  simp [mirror]

theorem same_height_routes (q : ℂ) :
    centeredXi (mirror q) + deriv centeredXi (mirror q) = conj (centeredXi q-deriv centeredXi q) ∧
    centeredXi (mirror q) - deriv centeredXi (mirror q) = conj (centeredXi q+deriv centeredXi q) := by
  have h := Wells.PhaseHalfTurn.half_turn_swaps_routes (conj q)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₁ h₂
  simpa only [mirror, map_add,map_sub,Wells.XiReflection.centeredXi_conj,
    Wells.RadialReturn.derivative_conjugate] using And.intro h₁ h₂

theorem mirror_current (q : ℂ) : current centeredXi (mirror q) = -current centeredXi q := by
  obtain ⟨h₁,h₂⟩ := same_height_routes q
  simp only [current,routeCurrent,h₁,h₂,normSq_conj]
  ring

def compatible (n p : Sphere) (q : ℂ) := side n p = Real.sign q.re
def outward (n p : Sphere) (q : ℂ) := side n p * current centeredXi q

theorem reversed_chart (n p : Sphere) (q : ℂ) :
    (compatible (opposite n) p (mirror q) ↔ compatible n p q) ∧
    outward (opposite n) p (mirror q) = outward n p q := by
  simp only [compatible,outward,opposite_side,(mirror_coordinates q).1,
    Real.sign_neg,neg_inj,mirror_current,neg_mul_neg,and_self,iff_self,true_and]

/-- The phase-2-facing planar chart keeps the height and the unsigned offset. -/
def planar (q : ℂ) : ℂ := ⟨|q.re|,q.im⟩

theorem planar_mirror (q : ℂ) : planar (mirror q) = planar q := by
  unfold planar
  rw [(mirror_coordinates q).1,(mirror_coordinates q).2,abs_neg]

theorem planar_position (q : ℂ) :
    (planar q).re = |q.re| ∧ (planar q).im = q.im := ⟨rfl,rfl⟩

def energyTwo (q : ℂ) : ℝ := normSq (centeredXi q + deriv centeredXi q)
def energySix (q : ℂ) : ℝ := normSq (centeredXi q - deriv centeredXi q)

/-- Lift the displayed energy to the sphere using the observer's hemisphere. -/
theorem phase_two_display (n p : Sphere) (q : ℂ) (h : compatible n p q) :
    energyTwo (planar q) = if side n p < 0 then energySix q else energyTwo q := by
  rw [show side n p = Real.sign q.re from h]
  rcases lt_trichotomy q.re 0 with hn|hz|hp
  · have he : planar q = mirror q := Complex.ext
      (by rw [(planar_position q).1,(mirror_coordinates q).1,abs_of_neg hn])
      (by rw [(planar_position q).2,(mirror_coordinates q).2])
    rw [Real.sign_of_neg hn,if_pos (by norm_num),he,energyTwo,(same_height_routes q).1,normSq_conj]
    rfl
  · have he : planar q = q := Complex.ext (abs_of_nonneg hz.ge) rfl
    simp [he,hz]
  · have he : planar q = q := Complex.ext (abs_of_pos hp) rfl
    rw [he,Real.sign_of_pos hp,if_neg (by norm_num)]

theorem equator_balance (n p : Sphere) (q : ℂ) (h : compatible n p q) (he : side n p=0) :
    energyTwo q = energySix q := by
  have hz : q.re=0 := by
    rcases lt_trichotomy q.re 0 with hn|hz|hp
    · rw [compatible,he,Real.sign_of_neg hn] at h
      norm_num at h
    · exact hz
    · rw [compatible,he,Real.sign_of_pos hp] at h
      norm_num at h
  exact Wells.RadialReturn.critical_line_equal_energies q hz

/-- An individual reflection summand in (31a) is unchanged by the frame reversal. -/
theorem same_reflection_square (q : ℂ) : ((mirror q)^2).im^2 = (q^2).im^2 := by
  simp only [pow_two,Complex.mul_im,(mirror_coordinates q).1,(mirror_coordinates q).2]
  ring

/-- Statement 3 is the same in either observer frame. It suffices to know the
hemisphere label of a state, without choosing a latitude scale. -/
theorem spherical_order_iff (n : Sphere) :
    (∀ (p : Sphere) (q : ℂ), compatible n p q → |q.re| < 1/2 → 0 ≤ outward n p q) ↔
      (∀ q, InHalfStrip q → 0 ≤ current centeredXi q) := by
  constructor
  · intro h q hq
    have hc : compatible n n q := (side_at_pole n).trans (Real.sign_of_pos hq.1).symm
    have he := h n q hc (by rw [abs_of_pos hq.1];exact hq.2)
    simpa [outward,side_at_pole] using he
  · intro h p q hc hb
    unfold outward
    rw [show side n p = Real.sign q.re from hc]
    rcases lt_trichotomy q.re 0 with hn|hz|hp
    · have hr := (mirror_coordinates q).1
      have hm : InHalfStrip (mirror q) := ⟨hr ▸ neg_pos.mpr hn,by rwa [hr,←abs_of_neg hn]⟩
      simpa only [mirror_current,Real.sign_of_neg hn,neg_one_mul] using h (mirror q) hm
    · simp [hz]
    · simpa only [Real.sign_of_pos hp,one_mul] using h q ⟨hp,(abs_of_pos hp) ▸ hb⟩

theorem spherical_order_implies_RH (n : Sphere)
    (h : ∀ (p : Sphere) (q : ℂ), compatible n p q → |q.re| < 1/2 → 0 ≤ outward n p q) :
    RiemannHypothesis := xi_current_nonneg_implies_RH ((spherical_order_iff n).mp h)

theorem spherical_order_iff_RH (n : Sphere) (hp : ClassicalXiProduct) :
    (∀ (p : Sphere) (q : ℂ), compatible n p q → |q.re| < 1/2 → 0 ≤ outward n p q) ↔
      RiemannHypothesis := by
  rw [spherical_order_iff]
  exact ⟨xi_current_nonneg_implies_RH,fun hr q hq => ((xi_RH_iff_positive_current hp).mp hr q hq.1).le⟩

/-- Signed unit-budget readout of the indicator's displayed phase axis. -/
def signedDisplay (k : ℝ) : ℝ × ℝ :=
  let t := (1+k)*Real.pi/4
  let g := |Real.sin t|+|Real.cos t|
  (Real.sin t/g,Real.cos t/g)

private theorem four_signs (a : ℝ) (ha : 0<a) :
    (a/(|a|+|a|),a/(|a|+|a|)) = ((1/2:ℝ),1/2) ∧
    (a/(|a|+|-a|),-a/(|a|+|-a|)) = ((1/2:ℝ),-1/2) ∧
    (-a/(|-a|+|-a|),-a/(|-a|+|-a|)) = ((-1/2:ℝ),-1/2) ∧
    (-a/(|-a|+|a|),a/(|-a|+|a|)) = ((-1/2:ℝ),1/2) := by
  simp only [abs_neg,abs_of_pos ha,Prod.mk.injEq]
  have h : a/(a+a)=1/2 := by field_simp; ring
  simp [h,neg_div]

/-- The four price/edge equality marks in one eight-phase image cycle. -/
theorem signed_balance_positions :
    signedDisplay 0 = (1/2,1/2) ∧ signedDisplay 2 = (1/2,-1/2) ∧
    signedDisplay 4 = (-1/2,-1/2) ∧ signedDisplay 6 = (-1/2,1/2) := by
  have h := four_signs (Real.sqrt 2/2) (by positivity)
  unfold signedDisplay
  norm_num only [add_zero,one_mul]
  rw [show (3:ℝ)*Real.pi/4=Real.pi-Real.pi/4 by ring,
      show (5:ℝ)*Real.pi/4=Real.pi/4+Real.pi by ring,
      show (7:ℝ)*Real.pi/4=2*Real.pi-Real.pi/4 by ring]
  simpa only [Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_add_pi,Real.cos_add_pi,
    Real.sin_two_pi_sub,Real.cos_two_pi_sub,Real.sin_pi_div_four,Real.cos_pi_div_four,neg_div] using h

/-- The adjacent directed approaches to the two opposed balance marks, in
display addresses modulo eight. The endpoint alone discards the incoming side. -/
theorem four_directed_approaches (k j : Fin 8) :
    ((j=2 ∨ j=6) ∧ (k+1=j ∨ j+1=k)) ↔
      ((k=1 ∧ j=2) ∨ (k=3 ∧ j=2) ∨ (k=5 ∧ j=6) ∨ (k=7 ∧ j=6)) := by
  fin_cases k <;> fin_cases j <;> decide


/-- Each pair lists the starting and ending address of one incoming step. -/
def approaches : Finset (Fin 8 × Fin 8) :=
  {(1,2), (3,2), (5,6), (7,6)}

theorem mem_approaches (k j : Fin 8) :
    (k,j) ∈ approaches ↔ ((j=2 ∨ j=6) ∧ (k+1=j ∨ j+1=k)) := by
  rw [four_directed_approaches]
  simp [approaches]

/-- Address k has indicator angle (1+k)π/4. These four adjacent steps do
not cross the address cut, so the unsigned endpoint difference is the arc length. -/
def approachArc (edge : Fin 8 × Fin 8) : ℝ :=
  |(1+(edge.2.val:ℝ))*Real.pi/4 - (1+(edge.1.val:ℝ))*Real.pi/4|

theorem incoming_arc {edge : Fin 8 × Fin 8} (h : edge ∈ approaches) :
    approachArc edge = Real.pi/4 := by
  simp only [approaches,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    norm_num [approachArc,show (1:Fin 8).val = 1 from rfl,show (2:Fin 8).val = 2 from rfl,show (3:Fin 8).val = 3 from rfl,show (5:Fin 8).val = 5 from rfl,show (6:Fin 8).val = 6 from rfl,show (7:Fin 8).val = 7 from rfl] <;>
    first | (rw [abs_of_nonpos (by linarith [Real.pi_pos])]; ring) | (rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring)

/-- Fractions here measure unsigned angular span along the phase circle. The
four incoming edges have disjoint interiors; distinct edges are counted once. -/
def turnFraction (S : Finset (Fin 8 × Fin 8)) : ℝ :=
  (∑ edge ∈ S, approachArc edge)/(2*Real.pi)

theorem subset_fraction {S : Finset (Fin 8 × Fin 8)} (h : S ⊆ approaches) :
    turnFraction S = (S.card:ℝ)/8 := by
  have he : (∑ edge ∈ S, approachArc edge)=∑ _edge ∈ S, Real.pi/4 :=
    Finset.sum_congr rfl (fun _ he => incoming_arc (h he))
  rw [turnFraction,he,Finset.sum_const,nsmul_eq_mul]
  field_simp [Real.pi_ne_zero] <;> ring

theorem one_of_eight {edge : Fin 8 × Fin 8} (h : edge ∈ approaches) :
    turnFraction {edge}=1/8 := by
  rw [subset_fraction (Finset.singleton_subset_iff.mpr h)]
  simp

theorem four_on_full_turn : turnFraction approaches=1/2 := by
  rw [subset_fraction (Finset.Subset.refl _)]
  have h : approaches.card=4 := by decide
  rw [h]
  norm_num

/-- Both normalizations of any visible pair of distinct incoming directions. -/
theorem visible_pair {S : Finset (Fin 8 × Fin 8)} (hs : S ⊆ approaches) (hc : S.card=2) :
    turnFraction S=1/4 ∧ turnFraction S/turnFraction approaches=1/2 ∧
    ∀ edge ∈ S, turnFraction {edge}/turnFraction S=1/2 := by
  have h : turnFraction S=1/4 := by rw [subset_fraction hs,hc]; norm_num
  refine ⟨h,?_,?_⟩
  · rw [h,four_on_full_turn]; norm_num
  · intro edge he
    rw [one_of_eight (hs he),h]; norm_num

theorem half_turn_exchanges_approaches (k j : Fin 8) :
    (k+4,j+4) ∈ approaches ↔ (k,j) ∈ approaches := by
  fin_cases k <;> fin_cases j <;> decide

/-- With nonzero components, fixing the two magnitude shares leaves exactly
the four possible pairs of signed coordinates. The coordinates are already normalized. -/
theorem magnitude_fiber (P E u v : ℝ) (hP : 0<P) (hE : 0<E) :
    (|u|=P ∧ |v|=E) ↔
      ((u=P ∧ v=E) ∨ (u=P ∧ v= -E) ∨ (u= -P ∧ v= -E) ∨ (u= -P ∧ v=E)) := by
  constructor
  · rintro ⟨hu,hv⟩
    rcases le_total 0 u with p|p <;> rcases le_total 0 v with e|e
    · exact Or.inl ⟨(abs_of_nonneg p).symm.trans hu,(abs_of_nonneg e).symm.trans hv⟩
    · exact Or.inr (Or.inl ⟨(abs_of_nonneg p).symm.trans hu,by rw [abs_of_nonpos e] at hv;linarith⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [abs_of_nonpos p] at hu;linarith,(abs_of_nonneg e).symm.trans hv⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [abs_of_nonpos p] at hu;linarith,by rw [abs_of_nonpos e] at hv;linarith⟩))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [abs_of_pos hP,abs_of_pos hE]

private theorem gross_pos (t : ℝ) : 0 < |Real.sin t| + |Real.cos t| := by
  by_contra! h
  have hs : |Real.sin t|=0 := by linarith [abs_nonneg (Real.sin t),abs_nonneg (Real.cos t)]
  have hc : |Real.cos t|=0 := by linarith [abs_nonneg (Real.sin t),abs_nonneg (Real.cos t)]
  have e := Real.sin_sq_add_cos_sq t
  rw [abs_eq_zero.mp hs,abs_eq_zero.mp hc] at e
  norm_num at e

/-- The two magnitude curves differ by a sine divided by a positive square. -/
theorem display_difference (k : ℝ) :
    |(signedDisplay k).1|-|(signedDisplay k).2| =
    Real.sin (k*Real.pi/2) / (|Real.sin ((1+k)*Real.pi/4)|+|Real.cos ((1+k)*Real.pi/4)|)^2 := by
  let t := (1+k)*Real.pi/4
  have hg := gross_pos t
  have he := Real.cos_two_mul' t
  rw [show 2*t = k*Real.pi/2+Real.pi/2 by dsimp [t];ring,Real.cos_add_pi_div_two] at he
  change |Real.sin t/(|Real.sin t|+|Real.cos t|)| - |Real.cos t/(|Real.sin t|+|Real.cos t|)| =
    Real.sin (k*Real.pi/2)/(|Real.sin t|+|Real.cos t|)^2
  rw [abs_div,abs_div,abs_of_pos hg,←sub_div]
  have e : (|Real.sin t|-|Real.cos t|)*(|Real.sin t|+|Real.cos t|)=Real.sin (k*Real.pi/2) := by
    rw [show (|Real.sin t|-|Real.cos t|)*(|Real.sin t|+|Real.cos t|)=|Real.sin t|^2-|Real.cos t|^2 by ring,
      sq_abs,sq_abs]
    linarith
  rw [←e,pow_two]
  field_simp <;> ring

theorem balance_iff_even_phase (k : ℝ) :
    |(signedDisplay k).1| = |(signedDisplay k).2| ↔ ∃ m : ℤ, k=2*(m:ℝ) := by
  rw [←sub_eq_zero,display_difference,div_eq_zero_iff]
  have hg := sq_pos_of_pos (gross_pos ((1+k)*Real.pi/4))
  simp only [hg.ne',or_false,Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith only [hm]
  · rintro ⟨m,rfl⟩
    exact ⟨m,by ring⟩

end Wells.SphericalObserver
end

#print axioms Wells.SphericalObserver.side_at_pole
#print axioms Wells.SphericalObserver.opposite_side
#print axioms Wells.SphericalObserver.rotated_side
#print axioms Wells.SphericalObserver.mirror_coordinates
#print axioms Wells.SphericalObserver.same_height_routes
#print axioms Wells.SphericalObserver.mirror_current
#print axioms Wells.SphericalObserver.reversed_chart
#print axioms Wells.SphericalObserver.spherical_order_iff
#print axioms Wells.SphericalObserver.spherical_order_implies_RH
#print axioms Wells.SphericalObserver.spherical_order_iff_RH
#print axioms Wells.SphericalObserver.planar_mirror
#print axioms Wells.SphericalObserver.planar_position
#print axioms Wells.SphericalObserver.phase_two_display
#print axioms Wells.SphericalObserver.equator_balance
#print axioms Wells.SphericalObserver.same_reflection_square
#print axioms Wells.SphericalObserver.signed_balance_positions
#print axioms Wells.SphericalObserver.four_directed_approaches
#print axioms Wells.SphericalObserver.magnitude_fiber
#print axioms Wells.SphericalObserver.display_difference
#print axioms Wells.SphericalObserver.balance_iff_even_phase

#print axioms Wells.SphericalObserver.mem_approaches
#print axioms Wells.SphericalObserver.incoming_arc
#print axioms Wells.SphericalObserver.subset_fraction
#print axioms Wells.SphericalObserver.one_of_eight
#print axioms Wells.SphericalObserver.four_on_full_turn
#print axioms Wells.SphericalObserver.visible_pair
#print axioms Wells.SphericalObserver.half_turn_exchanges_approaches
