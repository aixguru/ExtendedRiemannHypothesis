module

public import Mathlib
public import Theorem6_Current

@[expose] public section

/-! # Exact changes in the height coordinate of the Pascal–Hasse rows
Uses equation (16) of the Essential manuscript, before multiplication by its
completion factor. The derivative and energy of the completed xi remain in
the other modules.
-/

noncomputable section
open Complex
namespace Wells.HeightShift

/-- The elementary Dirichlet mode with natural index k ≥ 0. -/
def mode (k : ℕ) (s : ℂ) : ℂ := ((k:ℂ)+1)^(-s)

def twist (k : ℕ) (t : ℝ) : ℂ := exp (-(t*Real.log ((k:ℝ)+1) : ℝ)*I)

def row (n : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n+1), (-1:ℂ)^k*(n.choose k : ℂ)*mode k s)/2^(n+1)

theorem mode_shift (k : ℕ) (s : ℂ) (t : ℝ) :
    mode k (s+t*I) = mode k s * twist k t := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast hp.ne'
  have hl : log ((k:ℂ)+1) = (Real.log ((k:ℝ)+1) : ℂ) := by
    rw [ofReal_log hp.le]; push_cast; rfl
  unfold mode twist
  rw [neg_add, cpow_add _ _ hn]
  congr 1
  rw [cpow_def_of_ne_zero hn, hl]
  congr 1
  push_cast
  ring

theorem norm_twist (k : ℕ) (t : ℝ) : ‖twist k t‖ = 1 := by
  simp [twist, norm_exp]

/-- Each term in the actual finite Hasse row acquires its own phase. -/
theorem row_shift (n : ℕ) (s : ℂ) (t : ℝ) :
    row n (s+t*I) = (∑ k ∈ Finset.range (n+1),
      (-1:ℂ)^k*(n.choose k : ℂ)*(mode k s * twist k t))/2^(n+1) := by
  simp only [row, mode_shift]

private theorem row0 (s : ℂ) : row 0 s = 1/2 := by simp [row,mode]

theorem row1 (s : ℂ) : row 1 s = (1-mode 1 s)/4 := by
  norm_num [row, Finset.sum_range_succ, mode]
  ring

private theorem row2 (s : ℂ) : row 2 s = (1-2*mode 1 s+mode 2 s)/8 := by
  norm_num [row, Finset.sum_range_succ, mode, Nat.choose]
  ring

private theorem mode_ne_zero (k : ℕ) (s : ℂ) : mode k s ≠ 0 := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast hp.ne'
  rw [mode, cpow_def_of_ne_zero hn]
  exact exp_ne_zero _

private theorem integer_phase (k : ℕ) {t : ℝ} (ht : twist k t = 1) :
    ∃ n : ℤ, -(t*Real.log ((k:ℝ)+1)) = n*(2*Real.pi) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp ht
  refine ⟨n,?_⟩
  have h := congrArg Complex.im hn
  simpa [mul_im, mul_re] using h

private theorem twist_two_three {t : ℝ} (ha : twist 1 t = 1) (hb : twist 2 t = 1) : t = 0 := by
  obtain ⟨m,hm⟩ := integer_phase 1 ha
  obtain ⟨n,hn⟩ := integer_phase 2 hb
  norm_num at hm hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcross : (2*Real.pi) * ((n:ℝ)*Real.log 2 - (m:ℝ)*Real.log 3) = 0 := by
    linear_combination (Real.log 3)*hm - (Real.log 2)*hn
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (by positivity))
  have habs := congrArg abs he
  simp only [abs_mul, abs_of_pos l2, abs_of_pos l3] at habs
  have hc (j : ℤ) : (j.natAbs : ℝ) = |(j:ℝ)| := by
    cases j with
    | ofNat n => simp
    | negSucc n =>
      simp only [Int.natAbs, Int.cast_negSucc, Nat.cast_succ]
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      ring
  rw [← hc, ← hc] at habs
  have hex := congrArg Real.exp habs
  simp only [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ)),
    Real.exp_log (by norm_num : 0 < (3:ℝ))] at hex
  have heq : (2:ℕ)^n.natAbs = 3^m.natAbs := by exact_mod_cast hex
  by_cases h : n.natAbs = 0
  · have h0 := Int.natAbs_eq_zero.mp h
    rw [h0] at hn
    simp only [Int.cast_zero, zero_mul, neg_eq_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_right l3.ne'
  · have hev : Even ((2:ℕ)^n.natAbs) := even_two.pow_of_ne_zero h
    have hod : Odd ((3:ℕ)^m.natAbs) := (by decide : Odd (3:ℕ)).pow
    rw [← heq] at hod
    exact ((Nat.not_even_iff_odd.mpr hod) hev).elim

/-- Even at one starting input, a common scalar cannot carry the first
three exact Hasse rows to a different height. -/
theorem first_three_determine_height (s : ℂ) (t : ℝ) (u : ℂ)
    (h : ∀ n : ℕ, n ≤ 2 → row n (s+t*I) = u*row n s) : t = 0 ∧ u = 1 := by
  have h0 := h 0 (by decide)
  simp only [row0] at h0
  have hu : u = 1 := by linear_combination -2*h0
  subst u
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [one_mul, row1] at h1
  simp only [one_mul, row2] at h2
  have he1 : mode 1 (s+t*I) = mode 1 s := by linear_combination -4*h1
  have he2 : mode 2 (s+t*I) = mode 2 s := by linear_combination 8*h2 + 2*he1
  have htw (k : ℕ) (hk : mode k (s+t*I) = mode k s) : twist k t = 1 := by
    rw [mode_shift] at hk
    apply mul_left_cancel₀ (mode_ne_zero k s)
    simpa using hk
  exact ⟨twist_two_three (htw 1 he1) (htw 2 he2), rfl⟩

/-- Squared magnitude of the first nonconstant Pascal–Hasse row. -/
theorem first_row_energy (σ y : ℝ) :
    normSq (row 1 ((σ:ℂ)+y*I)) =
      (1 + Real.exp (-σ*Real.log 2)^2 -
        2*Real.exp (-σ*Real.log 2)*Real.cos (y*Real.log 2))/16 := by
  let a := Real.exp (-σ * Real.log 2)
  change _ = (1 + a^2 - 2*a*Real.cos (y*Real.log 2))/16
  have hm : mode 1 (σ:ℂ) = (a:ℂ) := by
    unfold mode a
    norm_num only [Nat.cast_one, one_add_one_eq_two]
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0), ofReal_exp, ofReal_mul, ofReal_neg,
      ofReal_log (by norm_num : 0 ≤ (2:ℝ))]
    push_cast
    ring_nf
  have hr : (twist 1 y).re = Real.cos (y*Real.log 2) := by
    simp only [twist, Nat.cast_one, one_add_one_eq_two, Complex.exp_re, mul_re, mul_im,
      I_re, I_im, ofReal_re, ofReal_im, neg_im, neg_re, neg_zero, zero_mul, mul_zero, sub_zero,
      mul_one, add_zero, Real.exp_zero, one_mul, Real.cos_neg]
  have hnorm : normSq (twist 1 y) = 1 := by
    rw [normSq_eq_norm_sq, norm_twist]; norm_num
  rw [row1, normSq_div, normSq_sub, mode_shift, hm, normSq_mul, normSq_ofReal, hnorm]
  simp only [normSq_one, one_mul, mul_one, conj_re, re_ofReal_mul, hr]
  norm_num
  ring

/-- With displacement held fixed, advancing height by one can raise or
lower the magnitude of this exact row. -/
theorem first_row_moves_in_both_directions (σ : ℝ) :
    (∃ y : ℝ, normSq (row 1 ((σ:ℂ)+(y:ℂ)*I)) <
      normSq (row 1 ((σ:ℂ)+((y+1:ℝ):ℂ)*I))) ∧
    (∃ y : ℝ, normSq (row 1 ((σ:ℂ)+((y+1:ℝ):ℂ)*I)) <
      normSq (row 1 ((σ:ℂ)+(y:ℂ)*I))) := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.pi := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2:ℝ)) (by norm_num), Real.pi_gt_three]
  have hc : Real.cos (Real.log 2) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hlog hpos
  have hh : 0 < Real.exp (-σ*Real.log 2)*(1-Real.cos (Real.log 2)) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hc)
  constructor
  · refine ⟨0,?_⟩
    rw [first_row_energy, first_row_energy]
    simp only [zero_mul, zero_add, one_mul, Real.cos_zero, mul_one]
    linarith
  · refine ⟨Real.pi / Real.log 2,?_⟩
    rw [first_row_energy, first_row_energy, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul,
      add_comm Real.pi, Real.cos_add_pi, Real.cos_pi]
    linarith

end Wells.HeightShift
#print axioms Wells.HeightShift.mode_shift
#print axioms Wells.HeightShift.norm_twist
#print axioms Wells.HeightShift.row_shift
#print axioms Wells.HeightShift.first_three_determine_height
#print axioms Wells.HeightShift.first_row_energy
#print axioms Wells.HeightShift.first_row_moves_in_both_directions
