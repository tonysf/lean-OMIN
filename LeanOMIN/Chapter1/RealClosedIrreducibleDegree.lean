import LeanOMIN.Chapter1.OrderedPolynomialIntermediateValue
import LeanOMIN.Chapter1.RealClosedFiniteExtensions
import LeanOMIN.Chapter1.RealClosedQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# Irreducible degrees over real closed fields

A finite splitting field over a real closed field has a two-group as its
Galois group. Adjoining a square root of minus one gives a square-closed
intermediate field, so the remaining finite Galois extension is trivial.
-/

open Module Polynomial
open scoped IntermediateField Polynomial

namespace IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

private theorem adjoin_i_finrank_and_square_closed {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (i : L) (hi : i * i = -1) :
    finrank K K⟮i⟯ = 2 ∧ ∀ x : K⟮i⟯, IsSquare x := by
  let T := QuadraticAlgebra K (-1) 0
  letI : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
  let j : K⟮i⟯ := ⟨i, IntermediateField.mem_adjoin_simple_self K i⟩
  let e : T →ₐ[K] K⟮i⟯ := QuadraticAlgebra.lift ⟨j, by
    apply Subtype.ext
    simpa [j, Algebra.smul_def] using hi⟩
  have hT : finrank K T = 2 := QuadraticAlgebra.finrank_eq_two (-1 : K) 0
  have hle : finrank K K⟮i⟯ ≤ 2 := by
    have hq : aeval i (X ^ 2 + C 1 : K[X]) = 0 := by simp [pow_two, hi]
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K i)]
    calc
      _ ≤ (X ^ 2 + C 1 : K[X]).natDegree :=
        natDegree_le_of_dvd (minpoly.dvd K i hq) (X_pow_add_C_ne_zero (by decide) 1)
      _ = 2 := natDegree_X_pow_add_C
  have hge : 2 ≤ finrank K K⟮i⟯ := hT ▸
    LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective
  have hEq := le_antisymm hle hge
  refine ⟨hEq, fun x => ?_⟩
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (hT.trans hEq.symm)).mp e.injective
  obtain ⟨z, rfl⟩ := hs x
  exact (QuadraticAlgebra.isSquare_neg_one_zero z).map e

/-- Every irreducible polynomial over a real closed ordered field has
degree at most two. -/
theorem irreducible_natDegree_le_two {p : K[X]} (hp : Irreducible p) : p.natDegree ≤ 2 := by
  classical
  let q : K[X] := X ^ 2 + C 1
  let L := (p * q).SplittingField
  letI : IsGalois K L := ⟨⟩
  have hSplit : ((p.map (algebraMap K L)) * q.map (algebraMap K L)).Splits := by
    simpa only [Polynomial.map_mul] using Polynomial.SplittingField.splits (p * q)
  have hqDegree : (q.map (algebraMap K L)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
    exact natDegree_X_pow_add_C
  have hq : q.map (algebraMap K L) ≠ 0 := by intro h; simp [h] at hqDegree
  have hpL : p.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hp.ne_zero
  have hprod := mul_ne_zero hpL hq
  have hSplitQ := hSplit.of_dvd hprod (dvd_mul_left (q.map (algebraMap K L)) (p.map (algebraMap K L)))
  obtain ⟨i, hi⟩ := hSplitQ.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hqDegree]; decide))
  have hi' : i * i = -1 := by
    have h : i * i + 1 = 0 := by simpa [q, pow_two] using hi
    exact eq_neg_iff_add_eq_zero.mpr h
  let J := K⟮i⟯
  obtain ⟨hJ, hSquare⟩ := adjoin_i_finrank_and_square_closed (K := K) i hi'
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (isPGroup_gal K L)
  have hKL : finrank K L = 2 ^ n := (IsGalois.card_aut_eq_finrank K L).symm.trans hn
  have hDvd : finrank J L ∣ 2 ^ n := by
    rw [← hKL, ← finrank_mul_finrank K J L]
    exact dvd_mul_left _ _
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
  have hG : IsPGroup 2 Gal(L/J) := IsPGroup.iff_card.mpr
    ⟨m, (IsGalois.card_aut_eq_finrank J L).trans hm⟩
  have hOne := LeanOMIN.finrank_eq_one_of_isSquare_of_isPGroup_gal J L hSquare hG
  have hTwo : finrank K L = 2 := by
    rw [← finrank_mul_finrank K J L, hJ, hOne, mul_one]
  have hSplitP := hSplit.of_dvd hprod (dvd_mul_right (p.map (algebraMap K L)) (q.map (algebraMap K L)))
  have hdvd := hp.natDegree_dvd_finrank hSplitP
  rw [hTwo] at hdvd
  exact Nat.le_of_dvd (by decide) hdvd

/-- Polynomials over a real closed ordered field have intermediate values. -/
theorem hasOrderedIntermediateValue : HasOrderedIntermediateValue K :=
  hasOrderedIntermediateValue_of_irreducible_natDegree_le_two
    (fun _ hp => irreducible_natDegree_le_two hp)

end IsRealClosed
