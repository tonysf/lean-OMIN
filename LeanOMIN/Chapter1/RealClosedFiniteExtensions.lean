import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Sylow

/-!
# Finite extensions of real closed fields

The odd-degree root axiom rules out finite extensions of odd degree
greater than one. The fixed field of a Sylow two-subgroup then shows
that the Galois group of a finite Galois extension is a two-group.
-/

open Module Polynomial
open scoped IntermediateField Polynomial

private theorem finrank_fixedField_eq_index (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (H : Subgroup Gal(L/K)) :
    finrank K (IntermediateField.fixedField H) = H.index := by
  have hmul : finrank K (IntermediateField.fixedField H) * Nat.card H = Nat.card Gal(L/K) := by
    rw [← IntermediateField.finrank_fixedField_eq_card, finrank_mul_finrank,
      IsGalois.card_aut_eq_finrank]
  exact mul_right_cancel₀ (Nat.card_pos (α := H)).ne' (hmul.trans (Subgroup.index_mul_card H).symm)

namespace IsRealClosed

variable {K : Type*} [Field K] [IsRealClosed K]

/-- An irreducible of odd degree over a real closed field is linear. -/
theorem irreducible_natDegree_eq_one_of_odd {p : K[X]} (hp : Irreducible p)
    (hOdd : Odd p.natDegree) : p.natDegree = 1 := by
  obtain ⟨x, hx⟩ := exists_isRoot_of_odd_natDegree hOdd
  exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hp hx)

variable (K) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Every finite extension of odd degree over a real closed field has degree one. -/
theorem finrank_eq_one_of_odd (hOdd : Odd (finrank K L)) : finrank K L = 1 := by
  rw [← IntermediateField.bot_eq_top_iff_finrank_eq_one]
  apply IntermediateField.bot_eq_top_of_finrank_adjoin_eq_one
  intro x
  have hx := IsIntegral.of_finite K x
  rw [IntermediateField.adjoin.finrank hx]
  exact irreducible_natDegree_eq_one_of_odd (minpoly.irreducible hx)
    (hOdd.of_dvd_nat (minpoly.degree_dvd hx))

/-- The Galois group of every finite Galois extension of a real closed
field is a two-group. -/
theorem isPGroup_gal [IsGalois K L] : IsPGroup 2 Gal(L/K) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Gal(L/K) := Classical.choice inferInstance
  let H : Subgroup Gal(L/K) := P.toSubgroup
  let J := IntermediateField.fixedField H
  have hIndex : finrank K J = H.index := finrank_fixedField_eq_index K L H
  have hOdd : Odd (finrank K J) := by
    rw [hIndex, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  have hone : H.index = 1 := hIndex.symm.trans (finrank_eq_one_of_odd K J hOdd)
  have hcard : Nat.card Gal(L/K) = Nat.card H := by
    simpa only [hone, one_mul] using (Subgroup.index_mul_card H).symm
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
  exact IsPGroup.iff_card.mpr ⟨n, hcard.trans hn⟩

end IsRealClosed

namespace LeanOMIN

private theorem finrank_ne_two_of_isSquare (F E : Type*) [Field F] [CharZero F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hsquare : ∀ x : F, IsSquare x) :
    finrank F E ≠ 2 := by
  intro hTwo
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F E
  have hIntegral := IsIntegral.of_finite F x
  let p := minpoly F x
  have hp : Irreducible p := minpoly.irreducible hIntegral
  have hd : p.natDegree = 2 := by
    exact ((Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hx).trans hTwo
  have hA : p.coeff 2 ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  obtain ⟨y, hy⟩ := exists_quadratic_eq_zero hA (hsquare (discrim (p.coeff 2) (p.coeff 1) (p.coeff 0)))
  have hEval : p.eval y = p.coeff 2 * (y * y) + p.coeff 1 * y + p.coeff 0 := by
    rw [eval_eq_sum_range, hd]
    norm_num [Finset.sum_range_succ, pow_two]
    ring
  exact hp.not_isRoot_of_natDegree_ne_one (by omega) (show p.IsRoot y from hEval.trans hy)

/-- A square-closed field of characteristic zero has trivial finite Galois
extensions whose Galois group is a two-group. -/
theorem finrank_eq_one_of_isSquare_of_isPGroup_gal (F E : Type*) [Field F] [CharZero F]
    [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hsquare : ∀ x : F, IsSquare x) (hG : IsPGroup 2 Gal(E/F)) : finrank F E = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  cases n with
  | zero => simpa only [pow_zero, IsGalois.card_aut_eq_finrank] using hn
  | succ n =>
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (show 2 ^ n ∣ Nat.card Gal(E/F) by
      rw [hn, pow_succ]
      exact dvd_mul_right _ _)
    have hIndex : H.index = 2 := by
      have h := Subgroup.index_mul_card H
      rw [hH, hn, pow_succ, mul_comm (2 ^ n)] at h
      exact mul_right_cancel₀ (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) h
    exact (finrank_ne_two_of_isSquare F (IntermediateField.fixedField H) hsquare
      ((finrank_fixedField_eq_index F E H).trans hIndex)).elim

end LeanOMIN
