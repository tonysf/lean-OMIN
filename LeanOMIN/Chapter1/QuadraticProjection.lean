import LeanOMIN.Chapter1.SemialgebraicSets
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# Projection of a quadratic equation

A parameterized quadratic equation is solvable in a real closed field
exactly on the sign set given by its discriminant and its affine
degeneracies.
-/

open Set

namespace LeanOMIN

private theorem exists_quadratic_eq_zero_iff {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (a b c : R) :
    (∃ x, a * (x * x) + b * x + c = 0) ↔
      (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ 0 ≤ discrim a b c) := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, zero_add, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hb : b = 0
      · exact Or.inr (by simpa only [hb, zero_mul, zero_add] using hx)
      · exact Or.inl hb
    · rintro (hb | rfl)
      · refine ⟨-c / b, ?_⟩
        field_simp
        ring
      · exact ⟨0, by simp⟩
  · simp only [ha, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨x, hx⟩
      rw [discrim_eq_sq_of_quadratic_eq_zero hx]
      exact sq_nonneg _
    · intro h
      exact exists_quadratic_eq_zero ha (IsSquare.of_nonneg h)

/-- The projection of a polynomial-coefficient quadratic equation in
one variable is semialgebraic over any real closed field. -/
theorem IsSemialgebraic.exists_quadratic_eq_zero {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}
    (a b c : MvPolynomial (Fin n) R) :
    IsSemialgebraic {x : Fin n → R | ∃ y : R,
      MvPolynomial.eval x a * (y * y) + MvPolynomial.eval x b * y + MvPolynomial.eval x c = 0} := by
  let D := discrim a b c
  have hD (x : Fin n → R) :
      MvPolynomial.eval x D = discrim (MvPolynomial.eval x a) (MvPolynomial.eval x b) (MvPolynomial.eval x c) := by
    change MvPolynomial.eval x (discrim a b c) = _
    simp [discrim, MvPolynomial.eval_sub, MvPolynomial.eval_mul]
  have hObs :=
    ((IsSemialgebraic.zero a).inter ((IsSemialgebraic.zero b).compl.union (IsSemialgebraic.zero c))).union
      ((IsSemialgebraic.zero a).compl.inter (IsSemialgebraic.positive (-D)).compl)
  convert hObs using 1
  ext x
  simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, MvPolynomial.eval_neg,
    hD, neg_pos, not_lt]
  exact exists_quadratic_eq_zero_iff _ _ _

private theorem sq_mul_root {R : Type*} [CommRing R] {r d : R} (h : r ^ 2 = d) (v : R) :
    (v * r) ^ 2 = v ^ 2 * d := by rw [mul_pow, h]

/-- Compare an affine expression in a nonnegative square root using
polynomial signs only. -/
theorem affine_nonnegative_root_pos_iff {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {u v r d : R}
    (hr : 0 ≤ r) (hd : r ^ 2 = d) :
    0 < u + v * r ↔ (0 < u ∧ 0 ≤ v) ∨ (0 < v ∧ u ^ 2 < v ^ 2 * d) ∨
      (v < 0 ∧ 0 < u ∧ v ^ 2 * d < u ^ 2) := by
  by_cases hv : 0 ≤ v
  · have hvr := mul_nonneg hv hr
    constructor
    · intro h
      by_cases hu : 0 < u
      · exact Or.inl ⟨hu, hv⟩
      · have hv' : 0 < v := lt_of_le_of_ne hv (fun he => by
          apply hu
          simpa [← he] using h)
        have hlt : -u < v * r := by linarith
        have hsq := (sq_lt_sq₀ (neg_nonneg.mpr (le_of_not_gt hu)) hvr).mpr hlt
        exact Or.inr (Or.inl ⟨hv', by simpa only [neg_sq, sq_mul_root hd v] using hsq⟩)
    · rintro (⟨hu, _⟩ | ⟨_, hs⟩ | ⟨hv', _, _⟩)
      · exact add_pos_of_pos_of_nonneg hu hvr
      · by_cases hu : 0 < u
        · exact add_pos_of_pos_of_nonneg hu hvr
        · have hs' : (-u) ^ 2 < (v * r) ^ 2 := by
            simpa only [neg_sq, sq_mul_root hd v] using hs
          have hlt := (sq_lt_sq₀ (neg_nonneg.mpr (le_of_not_gt hu)) hvr).mp hs'
          linarith
      · exact (hv'.not_ge hv).elim
  · have hv' : v < 0 := lt_of_not_ge hv
    have hvr : 0 ≤ (-v) * r := mul_nonneg (neg_nonneg.mpr hv'.le) hr
    have hsq : ((-v) * r) ^ 2 = v ^ 2 * d := by rw [sq_mul_root hd, neg_sq]
    constructor
    · intro h
      have hlt : (-v) * r < u := by linarith
      have hu := hvr.trans_lt hlt
      exact Or.inr (Or.inr ⟨hv', hu, hsq ▸ (sq_lt_sq₀ hvr hu.le).mpr hlt⟩)
    · rintro (⟨_, hv''⟩ | ⟨hv'', _⟩ | ⟨_, hu, hs⟩)
      · exact (hv hv'').elim
      · exact (hv hv''.le).elim
      · have hlt := (sq_lt_sq₀ hvr hu.le).mp (hsq.symm ▸ hs)
        linarith

/-- Substituting a nonnegative square root of a polynomial in an affine
expression preserves semialgebraicity of its strict positivity locus. -/
theorem IsSemialgebraic.exists_nonnegative_root_affine_pos {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}
    (u v d : MvPolynomial (Fin n) R) :
    IsSemialgebraic {x : Fin n → R | ∃ r : R, 0 ≤ r ∧ r ^ 2 = MvPolynomial.eval x d ∧
      0 < MvPolynomial.eval x u + MvPolynomial.eval x v * r} := by
  let V := v ^ 2 * d
  let U := u ^ 2
  have h :=
    (IsSemialgebraic.positive (-d)).compl.inter
      (((IsSemialgebraic.positive u).inter (IsSemialgebraic.positive (-v)).compl).union
        (((IsSemialgebraic.positive v).inter (IsSemialgebraic.positive (V - U))).union
          ((IsSemialgebraic.positive (-v)).inter
            ((IsSemialgebraic.positive u).inter (IsSemialgebraic.positive (U - V))))))
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, MvPolynomial.eval_neg,
    neg_pos, not_lt, V, U, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_sub,
    sub_pos]
  constructor
  · rintro ⟨r, hr, he, hp⟩
    exact ⟨he ▸ sq_nonneg _, (affine_nonnegative_root_pos_iff hr he).mp hp⟩
  · rintro ⟨hd, hp⟩
    obtain ⟨s, hs⟩ := IsSquare.of_nonneg hd
    have he : |s| ^ 2 = MvPolynomial.eval x d := by rw [sq_abs, pow_two, hs]
    exact ⟨|s|, abs_nonneg _, he, (affine_nonnegative_root_pos_iff (abs_nonneg _) he).mpr hp⟩

end LeanOMIN
