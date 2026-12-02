import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square roots in the quadratic extension of a real closed field

For `u + v i` with `v ≠ 0`, choose `r ≥ 0` with `r² = u² + v²`.
The positive quantity `(r + u) / 2` gives a nonzero real part of a square
root, and `v / (2 * s)` gives the imaginary part.
-/

namespace QuadraticAlgebra

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Every element of the extension adjoining a square root of `-1` to
a real closed ordered field is a square. -/
theorem isSquare_neg_one_zero (z : QuadraticAlgebra K (-1) 0) : IsSquare z := by
  obtain ⟨u, v⟩ := z
  by_cases hv : v = 0
  · subst v
    rcases IsRealClosed.isSquare_or_isSquare_neg u with ⟨s, hs⟩ | ⟨t, ht⟩
    · refine ⟨⟨s, 0⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa only [re_mul, mul_zero, add_zero] using hs
      · simp
    · refine ⟨⟨0, t⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · change u = 0 * 0 + -1 * t * t
        rw [zero_mul, zero_add, neg_one_mul, neg_mul]
        exact neg_eq_iff_eq_neg.mp ht
      · simp
  · obtain ⟨r₀, hr₀⟩ : IsSquare (u ^ 2 + v ^ 2) :=
      IsSquare.of_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v))
    let r := |r₀|
    have hr : r ^ 2 = u ^ 2 + v ^ 2 := by
      change |r₀| ^ 2 = u ^ 2 + v ^ 2
      rw [sq_abs]
      simpa only [pow_two] using hr₀.symm
    have hlt : -u < r := by
      by_contra! h
      have hsq : r * r ≤ u * u := by
        simpa only [neg_mul_neg] using mul_self_le_mul_self (abs_nonneg r₀) h
      nlinarith only [hr, hsq, sq_pos_of_ne_zero hv]
    have hhalf : 0 < (r + u) / 2 := div_pos (by linarith only [hlt]) zero_lt_two
    obtain ⟨s, hs₀⟩ := IsSquare.of_nonneg hhalf.le
    have hs : s ^ 2 = (r + u) / 2 := by simpa only [pow_two] using hs₀.symm
    have hs_ne : s ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : 2 ≠ 0)] at hs
      exact hhalf.ne' hs.symm
    let t := v / (2 * s)
    have ht : t ^ 2 = (r - u) / 2 := by
      change (v / (2 * s)) ^ 2 = (r - u) / 2
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hs_ne)) two_ne_zero,
        mul_pow, hs]
      linear_combination -2 * hr
    refine ⟨⟨s, t⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · change u = s * s + -1 * t * t
      rw [neg_one_mul, neg_mul, ← pow_two s, ← pow_two t, hs, ht]
      ring
    · change v = s * t + t * s + 0 * t * t
      dsimp only [t]
      field_simp [hs_ne]
      ring

end QuadraticAlgebra
