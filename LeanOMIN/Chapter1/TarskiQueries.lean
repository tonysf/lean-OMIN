import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.NormNum

/-!
# Signed queries and sign patterns

A signed query sums the sign of a weight polynomial over the distinct roots
of a sampling polynomial. Evaluating a product of one-coordinate indicator
polynomials recovers the count for a prescribed simultaneous sign pattern.
-/

open scoped BigOperators Polynomial

namespace LeanOMIN

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The signed root count, taking each real root once. -/
noncomputable def tarskiQuery (p q : R[X]) : ℤ := by
  classical
  exact ∑ x ∈ p.roots.toFinset, (SignType.sign (q.eval x) : ℤ)

omit [IsStrictOrderedRing R] in
/-- The degree of the sampling polynomial bounds every signed query. -/
theorem tarskiQuery_bounds (p q : R[X]) :
    -(p.natDegree : ℤ) ≤ tarskiQuery p q ∧ tarskiQuery p q ≤ (p.natDegree : ℤ) := by
  classical
  have hc : (p.roots.toFinset.card : ℤ) ≤ (p.natDegree : ℤ) := by
    exact_mod_cast p.roots.toFinset_card_le.trans (Polynomial.card_roots' p)
  have hlo : (∑ x ∈ p.roots.toFinset, (-1 : ℤ)) ≤ tarskiQuery p q := by
    apply Finset.sum_le_sum
    intro x _
    cases SignType.sign (q.eval x) <;> decide
  have hhi : tarskiQuery p q ≤ ∑ x ∈ p.roots.toFinset, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro x _
    cases SignType.sign (q.eval x) <;> decide
  exact ⟨(neg_le_neg hc).trans (by simpa using hlo), hhi.trans (by simpa using hc)⟩

private noncomputable def signIndicator {k : ℕ} (i : Fin k) (s : SignType) : MvPolynomial (Fin k) ℤ :=
  match s with
  | .zero => 2 * (1 - MvPolynomial.X i ^ 2)
  | .pos => MvPolynomial.X i ^ 2 + MvPolynomial.X i
  | .neg => MvPolynomial.X i ^ 2 - MvPolynomial.X i

private theorem eval_signIndicator {k : ℕ} (s : Fin k → SignType) (i : Fin k) (t : SignType) :
    MvPolynomial.eval (fun j => (s j : ℤ)) (signIndicator i t) = if s i = t then 2 else 0 := by
  unfold signIndicator
  cases t <;> cases h : s i <;>
    simp [h, MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_add,
      SignType.neg_eq_neg_one, SignType.pos_eq_one, SignType.zero_eq_zero]

/-- Twice the indicator per coordinate, multiplied over all coordinates. -/
noncomputable def signPatternIndicator {k : ℕ} (s : Fin k → SignType) :
    MvPolynomial (Fin k) ℤ :=
  ∏ i, signIndicator i (s i)

theorem eval_signPatternIndicator {k : ℕ} (s t : Fin k → SignType) :
    MvPolynomial.eval (fun i => (s i : ℤ)) (signPatternIndicator t) =
      if s = t then (2 : ℤ) ^ k else 0 := by
  classical
  rw [signPatternIndicator, map_prod]
  simp only [eval_signIndicator]
  split_ifs with h
  · subst t
    simp
  · have hn : ∃ i, s i ≠ t i := not_forall.mp (fun he => h (funext he))
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem sign_eval_product {k : ℕ} (q : Fin k → R[X]) (d : Fin k →₀ ℕ) (x : R) :
    (SignType.sign ((∏ i, q i ^ d i).eval x) : ℤ) =
      ∏ i, (SignType.sign ((q i).eval x) : ℤ) ^ d i := by
  change (SignType.sign (Polynomial.evalRingHom x (∏ i, q i ^ d i)) : ℤ) = _
  rw [map_prod]
  change ((signHom : R →*₀ SignType) (∏ i, (Polynomial.evalRingHom x) (q i ^ d i)) : ℤ) = _
  rw [map_prod]
  change SignType.castHom (α := ℤ) (∏ i, signHom ((Polynomial.evalRingHom x) (q i ^ d i))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [sign_pow]

/-- The scaled count is a finite integer combination of queries of products
of powers of the input polynomials. -/
theorem sum_signPatternIndicator_eq_queries {k : ℕ} (p : R[X]) (q : Fin k → R[X])
    (t : Fin k → SignType) :
    (∑ x ∈ p.roots.toFinset,
      MvPolynomial.eval (fun i => (SignType.sign ((q i).eval x) : ℤ)) (signPatternIndicator t)) =
      ∑ d ∈ (signPatternIndicator t).support,
        (signPatternIndicator t).coeff d * tarskiQuery p (∏ i, q i ^ d i) := by
  classical
  simp only [MvPolynomial.eval_eq', tarskiQuery]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [sign_eval_product]

/-- Positivity of the combination of signed queries detects occurrence of
the prescribed signs at a root. -/
theorem exists_root_signPattern_iff_queries_pos {k : ℕ} {p : R[X]} (hp : p ≠ 0)
    (q : Fin k → R[X]) (t : Fin k → SignType) :
    (∃ x : R, p.IsRoot x ∧ ∀ i, SignType.sign ((q i).eval x) = t i) ↔
      0 < ∑ d ∈ (signPatternIndicator t).support,
        (signPatternIndicator t).coeff d * tarskiQuery p (∏ i, q i ^ d i) := by
  classical
  rw [← sum_signPatternIndicator_eq_queries]
  simp only [eval_signPatternIndicator]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_pos_iff_of_pos_right (by positivity : 0 < (2 : ℤ) ^ k)]
  rw [Int.natCast_pos, Finset.card_pos]
  constructor
  · rintro ⟨x, hx, hsign⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx),
      funext hsign⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hroot, hsign⟩ := Finset.mem_filter.mp hx
    exact ⟨x, (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hroot),
      fun i => congrFun hsign i⟩

end LeanOMIN
