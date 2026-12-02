import LeanOMIN.Chapter1.OrderedFieldPolynomialSampling
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# Polynomial intermediate values from irreducible factor degrees

Over a real closed ordered field, an irreducible quadratic has negative
discriminant and keeps the sign of its leading coefficient. When every
irreducible has degree at most two, a polynomial sign change therefore
comes from a linear factor with its root in the interval.
-/

open Set
open scoped Polynomial

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

private theorem eval_mul_eval_pos_of_irreducible_quadratic
    {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 2) (a b : K) :
    0 < p.eval a * p.eval b := by
  let A := p.coeff 2
  let B := p.coeff 1
  let C₀ := p.coeff 0
  have hA : A ≠ 0 := by
    simpa only [A, ← hd, coeff_natDegree] using leadingCoeff_ne_zero.mpr hp.ne_zero
  have heval (x : K) : p.eval x = A * (x * x) + B * x + C₀ := by
    rw [eval_eq_sum_range, hd]
    norm_num [Finset.sum_range_succ, A, B, C₀, pow_two]
    ring
  have hDisc : discrim A B C₀ < 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hA (IsSquare.of_nonneg h)
    exact hp.not_isRoot_of_natDegree_ne_one (by omega) (show p.IsRoot x from (heval x).trans hx)
  have hpos (x : K) : 0 < A * p.eval x := by
    have he : 4 * (A * p.eval x) = (2 * A * x + B) ^ 2 - discrim A B C₀ := by
      rw [heval, discrim]
      ring
    nlinarith only [he, hDisc, sq_nonneg (2 * A * x + B)]
  have h := mul_pos (hpos a) (hpos b)
  rw [mul_mul_mul_comm] at h
  exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr hA)).mp h

omit [IsRealClosed K] in
private theorem exists_isRoot_Ioo_of_natDegree_one {p : K[X]} (hd : p.natDegree = 1)
    {a b : K} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ z ∈ Ioo a b, p.IsRoot z := by
  let A := p.coeff 1
  let B := p.coeff 0
  have hA : A ≠ 0 := by
    have hp : p ≠ 0 := by intro h; simp [h] at hd
    simpa only [A, ← hd, coeff_natDegree] using leadingCoeff_ne_zero.mpr hp
  let r := -B / A
  have hlin : p = C A * X + C B := eq_X_add_C_of_natDegree_le_one hd.le
  have he (x : K) : p.eval x = A * (x - r) := by
    rw [hlin, eval_add, eval_mul, eval_C, eval_C, eval_X]
    dsimp only [r]
    field_simp [hA]
    ring
  rw [he a, he b, mul_mul_mul_comm] at h
  have hcut : (a - r) * (b - r) < 0 := by
    by_contra! hn
    exact h.not_ge (mul_nonneg (mul_self_nonneg A) hn)
  have hr : r ∈ Ioo a b := by
    rcases mul_neg_iff.mp hcut with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · linarith
    · exact ⟨sub_neg.mp h₁, sub_pos.mp h₂⟩
  exact ⟨r, hr, by simp only [IsRoot.def, he, sub_self, mul_zero]⟩

/-- The degree bound on irreducibles gives polynomial intermediate values
by factoring the polynomial and finding a factor with opposite endpoint
signs. -/
private theorem exists_isRoot_Ioo_of_irreducible_natDegree_le_two
    (hDegree : ∀ p : K[X], Irreducible p → p.natDegree ≤ 2) (p : K[X])
    {a b : K} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ z ∈ Ioo a b, p.IsRoot z := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h
  | unit u hu =>
    have hd := natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
    rw [eq_C_of_natDegree_eq_zero hd, eval_C, eval_C] at h
    exact (h.not_ge (mul_self_nonneg _)).elim
  | mul t i _ hi iht =>
    rw [eval_mul, eval_mul, mul_mul_mul_comm] at h
    by_cases hI : i.eval a * i.eval b < 0
    · have hpos := hi.natDegree_pos
      have hle := hDegree i hi
      have hd : i.natDegree = 1 := by
        by_contra hne
        have htwo : i.natDegree = 2 := by omega
        exact (eval_mul_eval_pos_of_irreducible_quadratic hi htwo a b).not_gt hI
      obtain ⟨z, hz, hzi⟩ := exists_isRoot_Ioo_of_natDegree_one hd hab hI
      exact ⟨z, hz, by simp only [IsRoot.def] at hzi ⊢; rw [eval_mul, hzi, zero_mul]⟩
    · have hT : t.eval a * t.eval b < 0 := by
        by_contra! hn
        exact h.not_ge (mul_nonneg (le_of_not_gt hI) hn)
      obtain ⟨z, hz, hzt⟩ := iht hT
      exact ⟨z, hz, by simp only [IsRoot.def] at hzt ⊢; rw [eval_mul, hzt, mul_zero]⟩

/-- The degree characterization of real closed fields implies the
polynomial intermediate value property used by sign sampling. -/
theorem hasOrderedIntermediateValue_of_irreducible_natDegree_le_two
    (hDegree : ∀ p : K[X], Irreducible p → p.natDegree ≤ 2) : HasOrderedIntermediateValue K :=
  fun p _ _ hab h => exists_isRoot_Ioo_of_irreducible_natDegree_le_two hDegree p hab h

end Polynomial
