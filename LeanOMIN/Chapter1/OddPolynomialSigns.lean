import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

open scoped BigOperators Polynomial

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An odd-degree polynomial has opposite signs at two opposite radii over
any linearly ordered field. The lower terms are bounded by one lower power. -/
theorem exists_radius_eval_opposite_signs_of_odd_natDegree (p : K[X]) (h : Odd p.natDegree) :
    ∃ r : K, 0 < r ∧ ((p.eval (-r) < 0 ∧ 0 < p.eval r) ∨ (p.eval r < 0 ∧ 0 < p.eval (-r))) := by
  let d := p.natDegree
  let a := p.leadingCoeff
  let C := ∑ i ∈ Finset.range d, |p.coeff i|
  let tail (x : K) := ∑ i ∈ Finset.range d, p.coeff i * x ^ i
  have hd : 0 < d := by
    obtain ⟨k, hk⟩ := h
    change 0 < p.natDegree
    omega
  have hp : p ≠ 0 := fun hp => by simp [d, hp] at hd
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have haAbs : 0 < |a| := abs_pos.mpr ha
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg (p.coeff i)
  let r := C / |a| + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (div_nonneg hC haAbs.le)
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hCoeff : C < |a| * r := by
    calc
      C < C + |a| := lt_add_of_pos_right _ haAbs
      _ = (C / |a|) * |a| + 1 * |a| := by rw [div_mul_cancel₀ _ haAbs.ne', one_mul]
      _ = |a| * r := by
        change _ = |a| * (C / |a| + 1)
        rw [mul_comm |a|, add_mul]
  have hPow : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hTail (x : K) (hx : |x| = r) : |tail x| < |a| * r ^ d := by
    calc
      |tail x| ≤ ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * r ^ (d - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow, hx]
        have hi' := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (abs_nonneg _)
      _ = C * r ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      _ < (|a| * r) * r ^ (d - 1) := mul_lt_mul_of_pos_right hCoeff (pow_pos hrPos _)
      _ = |a| * r ^ d := by rw [hPow]; ac_rfl
  have he (x : K) : p.eval x = tail x + a * x ^ d := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
  have hPlus := abs_lt.mp (hTail r (abs_of_pos hrPos))
  have hMinus := abs_lt.mp (hTail (-r) (by rw [abs_neg, abs_of_pos hrPos]))
  refine ⟨r, hrPos, ?_⟩
  rcases lt_or_gt_of_ne ha with haNeg | haPos
  · rw [abs_of_neg haNeg] at hPlus hMinus
    right
    constructor
    · rw [he]
      linarith only [hPlus.2]
    · rw [he, h.neg_pow]
      linarith only [hMinus.1]
  · rw [abs_of_pos haPos] at hPlus hMinus
    left
    constructor
    · rw [he, h.neg_pow]
      linarith only [hMinus.2]
    · rw [he]
      linarith only [hPlus.1]

/-- The sign-change input for Coste Exercise 1.9. -/
theorem exists_eval_neg_pos_of_odd_natDegree (p : K[X]) (h : Odd p.natDegree) :
    ∃ a b : K, p.eval a < 0 ∧ 0 < p.eval b := by
  obtain ⟨r, _, h₁ | h₂⟩ := p.exists_radius_eval_opposite_signs_of_odd_natDegree h
  · exact ⟨-r, r, h₁⟩
  · exact ⟨r, -r, h₂⟩

end Polynomial
