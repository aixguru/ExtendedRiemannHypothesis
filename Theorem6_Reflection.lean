module

public import Mathlib

@[expose] public section

/-!
# The squared reflection criterion in Theorem 6 of Royce Nathan Wells's manuscript

This file checks equation (31a) and the equivalence of statements 1 and 5.
The hypotheses on `F` are equation (1) and the absence of real zeros from
(27). The finite set `Z T` is specified by the manuscript's definition of
its same-height reflection representatives.

Checked with Lean 4.19.0 and Mathlib v4.19.0. From a matching Mathlib
checkout, run `lake env lean -DwarningAsError=true Theorem6_Reflection.lean`
using the path to this file.
-/

open scoped BigOperators ComplexConjugate

namespace Wells

noncomputable section

/-- Reflection across the centered critical line. -/
def reflect (q : ℂ) : ℂ := -conj q

/-- The weighted sum of the squared transverse readings. -/
def reflectionSum (Z : Finset ℂ) (w : ℂ → ℝ) : ℝ :=
  2 * ∑ q ∈ Z, w q * ((q ^ 2).im) ^ 2

lemma square_imaginary_part (q : ℂ) : (q ^ 2).im = 2 * q.re * q.im := by
  rw [pow_two, Complex.mul_im]
  ring

/-- The transverse reading changes sign under same-height reflection. -/
theorem reflection_reverses_transverse_reading (q : ℂ) :
    ((reflect q) ^ 2).im = -(q ^ 2).im := by
  simp only [square_imaginary_part, reflect, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, neg_neg]
  ring

/-- A point is fixed by reflection precisely on the centered critical line. -/
theorem reflection_fixed_iff (q : ℂ) : reflect q = q ↔ q.re = 0 := by
  constructor
  · intro h
    have hre : -q.re = q.re := by
      simpa only [reflect, Complex.neg_re, Complex.conj_re] using congrArg Complex.re h
    have hzero : 2 * q.re = 0 := calc
      2 * q.re = q.re - (-q.re) := by ring
      _ = 0 := sub_eq_zero.mpr hre.symm
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  · intro h
    exact Complex.ext (by simp [reflect, h]) (by simp [reflect])

/-- Both forms of equation (31a). -/
theorem equation_31a (Z : Finset ℂ) (w : ℂ → ℝ) :
    reflectionSum Z w = 8 * ∑ q ∈ Z, w q * q.re ^ 2 * q.im ^ 2 := by
  simp only [reflectionSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [square_imaginary_part]
  ring

/-- A positive weighted sum vanishes exactly when every representative lies on the line. -/
theorem reflectionSum_eq_zero_iff (Z : Finset ℂ) (w : ℂ → ℝ)
    (hw : ∀ q ∈ Z, 0 < w q) (hy : ∀ q ∈ Z, 0 < q.im) :
    reflectionSum Z w = 0 ↔ ∀ q ∈ Z, q.re = 0 := by
  rw [equation_31a]
  constructor
  · intro hsum q hq
    have hnonneg : ∀ z ∈ Z, 0 ≤ w z * z.re ^ 2 * z.im ^ 2 := fun z hz =>
      mul_nonneg (mul_nonneg (hw z hz).le (sq_nonneg _)) (sq_nonneg _)
    have htotal : (∑ z ∈ Z, w z * z.re ^ 2 * z.im ^ 2) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (by norm_num : (8 : ℝ) ≠ 0)
    have hle : w q * q.re ^ 2 * q.im ^ 2 ≤
        ∑ z ∈ Z, w z * z.re ^ 2 * z.im ^ 2 := Finset.single_le_sum hnonneg hq
    rw [htotal] at hle
    have hterm := le_antisymm hle (hnonneg q hq)
    have hre : q.re ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right
        (pow_ne_zero _ (hy q hq).ne'))).resolve_left (hw q hq).ne'
    by_contra hne
    exact (pow_ne_zero 2 hne) hre
  · intro h
    have htotal : (∑ q ∈ Z, w q * q.re ^ 2 * q.im ^ 2) = 0 :=
      Finset.sum_eq_zero fun q hq => by simp [h q hq]
    rw [htotal, mul_zero]

private theorem zero_im_ne_zero (F : ℂ → ℂ) (hreal : ∀ x : ℝ, F x ≠ 0)
    {q : ℂ} (hq : F q = 0) : q.im ≠ 0 := by
  intro him
  have hq_real : (q.re : ℂ) = q :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)
  exact hreal q.re (by rw [hq_real, hq])

private theorem exists_upper_right_representative (F : ℂ → ℂ)
    (heven : ∀ q : ℂ, F (-q) = F q) (hconj : ∀ q : ℂ, F (conj q) = conj (F q))
    (hreal : ∀ x : ℝ, F x ≠ 0) {q : ℂ} (hq : F q = 0) :
    ∃ r : ℂ, F r = 0 ∧ 0 ≤ r.re ∧ 0 < r.im ∧ r.im = |q.im| ∧
      (r.re = 0 ↔ q.re = 0) := by
  have him := zero_im_ne_zero F hreal hq
  have hupper : ∃ u : ℂ, F u = 0 ∧ 0 < u.im ∧ u.im = |q.im| ∧ u.re = q.re := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · exact ⟨conj q, by simp [hconj, hq], by simpa using neg_pos.mpr hneg,
        by simp [abs_of_neg hneg], Complex.conj_re q⟩
    · exact ⟨q, hq, hpos, (abs_of_pos hpos).symm, rfl⟩
  obtain ⟨u, hFu, hu_pos, hu_im, hu_re⟩ := hupper
  by_cases hside : 0 ≤ u.re
  · exact ⟨u, hFu, hside, hu_pos, hu_im, by rw [hu_re]⟩
  · refine ⟨reflect u, by simp [reflect, heven, hconj, hFu], ?_, ?_, ?_, ?_⟩
    · simpa only [reflect, Complex.neg_re, Complex.conj_re, neg_nonneg] using
        (lt_of_not_ge hside).le
    · simpa [reflect] using hu_pos
    · simpa [reflect] using hu_im
    · simp [reflect, hu_re]

/-- Fixed-height implication in both directions, using exactly the representatives in (31a). -/
theorem reflectionSum_eq_zero_iff_confinement_at_height (F : ℂ → ℂ)
    (heven : ∀ q : ℂ, F (-q) = F q) (hconj : ∀ q : ℂ, F (conj q) = conj (F q))
    (hreal : ∀ x : ℝ, F x ≠ 0) (T : ℝ) (Z : Finset ℂ)
    (hZ : ∀ q : ℂ, q ∈ Z ↔ F q = 0 ∧ 0 ≤ q.re ∧ 0 < q.im ∧ q.im ≤ T)
    (w : ℂ → ℝ) (hw : ∀ q ∈ Z, 0 < w q) :
    reflectionSum Z w = 0 ↔ ∀ q : ℂ, F q = 0 → |q.im| ≤ T → q.re = 0 := by
  rw [reflectionSum_eq_zero_iff Z w hw (fun q hq => ((hZ q).mp hq).2.2.1)]
  constructor
  · intro h q hq hheight
    obtain ⟨r, hFr, hre, him, hheight', hline⟩ :=
      exists_upper_right_representative F heven hconj hreal hq
    have hrT : r.im ≤ T := by rwa [hheight']
    exact hline.mp (h r ((hZ r).mpr ⟨hFr, hre, him, hrT⟩))
  · intro h q hq
    obtain ⟨hFq, _, hy, hyT⟩ := (hZ q).mp hq
    exact h q hFq (by simpa [abs_of_pos hy] using hyT)

/-- Theorem 6, statements 1 and 5: zero confinement is equivalent to vanishing at all heights. -/
theorem theorem6_one_iff_five (F : ℂ → ℂ)
    (heven : ∀ q : ℂ, F (-q) = F q) (hconj : ∀ q : ℂ, F (conj q) = conj (F q))
    (hreal : ∀ x : ℝ, F x ≠ 0) (Z : ℝ → Finset ℂ)
    (hZ : ∀ T > 0, ∀ q : ℂ, q ∈ Z T ↔ F q = 0 ∧ 0 ≤ q.re ∧ 0 < q.im ∧ q.im ≤ T)
    (w : ℂ → ℝ) (hw : ∀ T > 0, ∀ q ∈ Z T, 0 < w q) :
    (∀ q : ℂ, F q = 0 → q.re = 0) ↔ ∀ T > 0, reflectionSum (Z T) w = 0 := by
  constructor
  · intro h T hT
    exact (reflectionSum_eq_zero_iff_confinement_at_height F heven hconj hreal
      T (Z T) (hZ T hT) w (hw T hT)).mpr (fun q hq _ => h q hq)
  · intro h q hq
    have hT : 0 < |q.im| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    have hheight : |q.im| ≤ |q.im| + 1 := le_add_of_nonneg_right zero_le_one
    exact (reflectionSum_eq_zero_iff_confinement_at_height F heven hconj hreal
      (|q.im| + 1) (Z (|q.im| + 1)) (hZ _ hT) w (hw _ hT)).mp (h _ hT) q hq hheight

end

#print axioms Wells.reflection_reverses_transverse_reading
#print axioms Wells.reflection_fixed_iff
#print axioms Wells.equation_31a
#print axioms Wells.reflectionSum_eq_zero_iff_confinement_at_height
#print axioms Wells.theorem6_one_iff_five

end Wells
