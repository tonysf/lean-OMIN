import LeanOMIN.Chapter1.SemialgebraicSignFormulas
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Degree strata of polynomial families

A polynomial with polynomial coefficients may drop in degree when its
coefficients are specialized. The zero and degree strata depend on
finitely many coefficient equations.
-/

open Set

namespace LeanOMIN.IsSemialgebraic

section Degree

variable {R : Type*} [CommRing R] [LT R] {m : ℕ}

/-- A specialized polynomial vanishes exactly when all its finitely many
possibly nonzero coefficients vanish. -/
theorem specialization_eq_zero (p : Polynomial (MvPolynomial (Fin m) R)) :
    IsSemialgebraic {x | p.map (MvPolynomial.eval x) = 0} := by
  have he : {x | p.map (MvPolynomial.eval x) = 0} =
      ⋂ i : Fin (p.natDegree + 1), {x | MvPolynomial.eval x (p.coeff i) = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h i
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun q : Polynomial R => q.coeff i) h
    · intro h
      ext i
      by_cases hi : i ≤ p.natDegree
      · simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
          h ⟨i, Nat.lt_succ_of_le hi⟩
      · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi),
          map_zero, Polynomial.coeff_zero]
  rw [he]
  exact iInter_finite fun i => IsSemialgebraic.zero (p.coeff i)

/-- A bound on the degree after specializing is a finite collection of
coefficient equations. -/
theorem specialization_natDegree_le (p : Polynomial (MvPolynomial (Fin m) R)) (d : ℕ) :
    IsSemialgebraic {x | (p.map (MvPolynomial.eval x)).natDegree ≤ d} := by
  have he : {x | (p.map (MvPolynomial.eval x)).natDegree ≤ d} =
      ⋂ i : {i : Fin (p.natDegree + 1) // d < (i : ℕ)}, {x | MvPolynomial.eval x (p.coeff i.val) = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, Polynomial.natDegree_le_iff_coeff_eq_zero, Polynomial.coeff_map]
    constructor
    · exact fun h i => h i.val i.property
    · intro h i hi
      by_cases hip : i ≤ p.natDegree
      · exact h ⟨⟨i, Nat.lt_succ_of_le hip⟩, hi⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hip), map_zero]
  rw [he]
  exact iInter_finite fun i => IsSemialgebraic.zero (p.coeff i.val)

/-- The set where a specialized polynomial has a prescribed natural
degree is semialgebraic. The zero polynomial has natural degree zero. -/
theorem specialization_natDegree_eq (p : Polynomial (MvPolynomial (Fin m) R)) (d : ℕ) :
    IsSemialgebraic {x | (p.map (MvPolynomial.eval x)).natDegree = d} := by
  cases d with
  | zero => simpa only [Nat.le_zero] using specialization_natDegree_le p 0
  | succ d =>
    have he : {x | (p.map (MvPolynomial.eval x)).natDegree = d + 1} =
        {x | (p.map (MvPolynomial.eval x)).natDegree ≤ d + 1} ∩
          {x | (p.map (MvPolynomial.eval x)).natDegree ≤ d}ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
      omega
    rw [he]
    exact (specialization_natDegree_le p (d + 1)).inter (specialization_natDegree_le p d).compl

end Degree

section Signs

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {m : ℕ}

/-- A single sign condition on a multivariate polynomial is semialgebraic. -/
theorem sign_eq (p : MvPolynomial (Fin m) R) (s : SignType) :
    IsSemialgebraic {x | SignType.sign (MvPolynomial.eval x p) = s} := by
  cases s with
  | zero =>
    simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using IsSemialgebraic.zero p
  | neg =>
    simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, MvPolynomial.eval_neg, neg_pos] using
      IsSemialgebraic.positive (-p)
  | pos =>
    simpa only [SignType.pos_eq_one, sign_eq_one_iff] using IsSemialgebraic.positive p

/-- The leading sign after specializing is semialgebraic, including the
parameters where the degree drops. -/
theorem specialization_leadingCoeff_sign (p : Polynomial (MvPolynomial (Fin m) R)) (s : SignType) :
    IsSemialgebraic {x | SignType.sign (p.map (MvPolynomial.eval x)).leadingCoeff = s} := by
  have he : {x | SignType.sign (p.map (MvPolynomial.eval x)).leadingCoeff = s} =
      ⋃ i : Fin (p.natDegree + 1),
        {x | (p.map (MvPolynomial.eval x)).natDegree = i} ∩ {x | SignType.sign (MvPolynomial.eval x (p.coeff i)) = s} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hs
      let i : Fin (p.natDegree + 1) :=
        ⟨(p.map (MvPolynomial.eval x)).natDegree, Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩
      exact ⟨i, rfl, by simpa only [i, ← Polynomial.coeff_map, Polynomial.coeff_natDegree] using hs⟩
    · rintro ⟨i, hi, hs⟩
      simpa only [← Polynomial.coeff_map, ← hi, Polynomial.coeff_natDegree] using hs
  rw [he]
  exact iUnion_finite fun i => (specialization_natDegree_eq p i).inter (sign_eq (p.coeff i) s)

end Signs

end LeanOMIN.IsSemialgebraic
