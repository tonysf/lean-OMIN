import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.Splits

/-!
# Descartes' rule for split polynomials

For a polynomial that splits over an ordered field, every nonzero root is
positive or negative. Applying Descartes' rule to both (p(X)) and (p(-X))
gives exact counts because the two variations together cannot exceed the
difference between the largest and smallest nonzero coefficient indices.
-/

open scoped Polynomial

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- At fixed degree, coefficient signs determine the number of variations. -/
theorem signVariations_eq_of_sign_coeff_eq {p q : R[X]} (hdeg : p.degree = q.degree)
    (hs : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.signVariations = q.signVariations := by
  simp only [signVariations, coeffList, List.map_map, hdeg, Function.comp_def, hs]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Reflecting the variable multiplies the coefficient of index `k` by `(-1)^k`. -/
theorem coeff_comp_neg_X (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = p.coeff k * (-1) ^ k := by
  simpa only [C_neg, C_1, neg_mul, one_mul] using
    (comp_C_mul_X_coeff (p := p) (r := (-1 : R)) (n := k))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem natDegree_comp_negative_X (p : R[X]) :
    (p.comp (-X)).natDegree = p.natDegree := by
  simp only [natDegree, degree_comp_neg_X]

private theorem natTrailingDegree_comp_negative_X (p : R[X]) :
    (p.comp (-X)).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have hq : p.comp (-X) ≠ 0 := (comp_neg_X_eq_zero_iff.not.mpr hp)
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_comp_neg_X]
    exact mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hp) (pow_ne_zero _ (by simp))
  · apply natTrailingDegree_le_of_ne_zero
    have hc := coeff_natTrailingDegree_ne_zero.mpr hq
    rw [coeff_comp_neg_X] at hc
    exact left_ne_zero_of_mul hc

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eraseLead_comp_negative_X (p : R[X]) :
    (p.comp (-X)).eraseLead = p.eraseLead.comp (-X) := by
  ext k
  rw [eraseLead_coeff, natDegree_comp_negative_X, coeff_comp_neg_X,
    coeff_comp_neg_X, eraseLead_coeff]
  split <;> simp_all

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem natTrailingDegree_eraseLead_of_ne_zero {p : R[X]}
    (he : p.eraseLead ≠ 0) : p.eraseLead.natTrailingDegree = p.natTrailingDegree := by
  have hc := coeff_natTrailingDegree_ne_zero.mpr he
  have hlt : p.eraseLead.natTrailingDegree < p.natDegree :=
    (le_natDegree_of_ne_zero hc).trans_lt
      (p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he)
  rw [eraseLead_coeff_of_ne _ hlt.ne] at hc
  have hle := natTrailingDegree_le_of_ne_zero hc
  have hne := (hle.trans_lt hlt).ne
  refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_) hle
  rw [eraseLead_coeff_of_ne _ hne]
  exact coeff_natTrailingDegree_ne_zero.mpr (fun hp => he (by simp [hp]))

private theorem adjacent_variations (c e : R) (n : ℕ) (hc : c ≠ 0) (he : e ≠ 0) :
    (if SignType.sign c = -SignType.sign e then 1 else 0) +
      (if SignType.sign ((-1) ^ (n + 1) * c) = -SignType.sign ((-1) ^ n * e) then 1 else 0) =
      (1 : ℕ) := by
  rcases neg_one_pow_eq_or R n with hn | hn
  · simp only [pow_succ, hn, one_mul, neg_one_mul, Left.sign_neg]
    cases h₁ : SignType.sign c <;> cases h₂ : SignType.sign e <;>
      simp_all [SignType.neg_eq_self_iff, sign_eq_zero_iff]
  · simp only [pow_succ, hn, neg_mul, one_mul, neg_neg, Left.sign_neg]
    cases h₁ : SignType.sign c <;> cases h₂ : SignType.sign e <;>
      simp_all [SignType.neg_eq_self_iff, sign_eq_zero_iff]

/-- The sum of the variations of a polynomial and its reflection is bounded
by the width of its nonzero coefficient support. -/
theorem signVariations_add_comp_neg_X_le (p : R[X]) :
    p.signVariations + (p.comp (-X)).signVariations ≤ p.natDegree - p.natTrailingDegree := by
  let motive (d : ℕ) := ∀ p : R[X], p.natDegree = d →
    p.signVariations + (p.comp (-X)).signVariations ≤ p.natDegree - p.natTrailingDegree
  suffices h : ∀ d, motive d by exact h p.natDegree p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hpdeg
    by_cases hp : p = 0
    · simp [hp]
    have hcomp : p.comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr hp
    rw [signVariations_eq_eraseLead_add_ite hp, signVariations_eq_eraseLead_add_ite hcomp,
      eraseLead_comp_negative_X]
    by_cases he : p.eraseLead = 0
    · simp [he, leadingCoeff_ne_zero.mpr hp]
    have hlt : p.eraseLead.natDegree < p.natDegree :=
      p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he
    have htail := natTrailingDegree_eraseLead_of_ne_zero he
    have ht : p.natTrailingDegree ≤ p.eraseLead.natDegree := by
      rw [← htail]
      exact le_natDegree_of_ne_zero (coeff_natTrailingDegree_ne_zero.mpr he)
    have hsm := ih p.eraseLead.natDegree (hpdeg ▸ hlt) p.eraseLead rfl
    by_cases hg : p.natDegree = p.eraseLead.natDegree + 1
    · have hOne := adjacent_variations p.leadingCoeff p.eraseLead.leadingCoeff p.eraseLead.natDegree
        (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr he)
      simp only [comp_neg_X_leadingCoeff_eq]
      rw [← hg] at hOne
      omega
    · split <;> split <;> omega

private theorem rootMultiplicity_comp_negative_X (p : R[X]) (a : R) :
    (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  rw [rootMultiplicity_eq_natTrailingDegree, rootMultiplicity_eq_natTrailingDegree]
  have h : (-X : R[X]).comp (X + C a) = (X + C (-a)).comp (-X) := by simp [add_comm]
  rw [comp_assoc, h, ← comp_assoc, natTrailingDegree_comp_negative_X]

/-- Reflection of the variable negates all roots, preserving multiplicity. -/
theorem roots_comp_neg_X_eq_map_neg (p : R[X]) :
    (p.comp (-X)).roots = p.roots.map (fun x => -x) := by
  classical
  apply Multiset.ext.mpr
  intro a
  rw [count_roots, rootMultiplicity_comp_negative_X, ← count_roots]
  simpa using
    (Multiset.count_map_eq_count' (fun x : R => -x) p.roots neg_injective (-a)).symm

omit [IsStrictOrderedRing R] in
private theorem root_sign_counts (m : Multiset R) :
    m.countP (0 < ·) + m.countP (· < 0) + m.count 0 = m.card := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [ha, ha.ne', ha.not_gt]
      omega
    · simpa [Multiset.countP_cons, Multiset.count_cons, Nat.add_assoc] using congrArg (· + 1) ih
    · simp [ha, ha.ne, ha.not_gt]
      omega

/-- Descartes' rule is exact when all roots lie in the ordered field. -/
theorem signVariations_eq_countP_pos_of_splits (p : R[X]) (hp : p.Splits) :
    p.signVariations = p.roots.countP (0 < ·) := by
  have huv := p.signVariations_add_comp_neg_X_le
  have hlo := p.roots_countP_pos_le_signVariations
  have hhi := (p.comp (-X)).roots_countP_pos_le_signVariations
  rw [roots_comp_neg_X_eq_map_neg, Multiset.countP_map] at hhi
  have hhi' : p.roots.countP (· < 0) ≤ (p.comp (-X)).signVariations := by
    simpa [Multiset.countP_eq_card_filter] using hhi
  have hcount := root_sign_counts p.roots
  rw [count_roots, rootMultiplicity_eq_natTrailingDegree', ← hp.natDegree_eq_card_roots] at hcount
  omega

/-- The variation of the reflected polynomial counts negative roots of the
original split polynomial. -/
theorem signVariations_comp_neg_X_eq_countP_neg_of_splits (p : R[X]) (hp : p.Splits) :
    (p.comp (-X)).signVariations = p.roots.countP (· < 0) := by
  rw [signVariations_eq_countP_pos_of_splits _ hp.comp_neg_X,
    roots_comp_neg_X_eq_map_neg, Multiset.countP_map]
  simp [Multiset.countP_eq_card_filter]

end Polynomial
