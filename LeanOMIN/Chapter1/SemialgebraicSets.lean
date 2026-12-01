import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.RealField
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.Polynomial

/-!
# Semialgebraic sets

Coste's definition uses the Boolean combinations of polynomial equalities
and strict inequalities. Polynomial substitution preserves this class,
and every semialgebraic set is definable in an o-minimal expansion of the
real field.
-/

open Set Function

namespace LeanOMIN

/-- Boolean combinations of polynomial equations and strict inequalities. -/
inductive IsSemialgebraic {R : Type*} [CommRing R] [LT R] {n : ℕ} : Set (Fin n → R) → Prop
  | univ : IsSemialgebraic (univ : Set (Fin n → R))
  | zero (P : MvPolynomial (Fin n) R) : IsSemialgebraic {x | MvPolynomial.eval x P = 0}
  | positive (P : MvPolynomial (Fin n) R) : IsSemialgebraic {x | 0 < MvPolynomial.eval x P}
  | compl {A} : IsSemialgebraic A → IsSemialgebraic Aᶜ
  | union {A B} : IsSemialgebraic A → IsSemialgebraic B → IsSemialgebraic (A ∪ B)

namespace IsSemialgebraic

variable {R : Type*} [CommRing R] [LT R] {m n : ℕ}

theorem inter {A B : Set (Fin n → R)} (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) :
    IsSemialgebraic (A ∩ B) := by
  simpa only [compl_union, compl_compl] using (hA.compl.union hB.compl).compl

omit [LT R] in
private theorem eval_bind {P : MvPolynomial (Fin n) R} (Q : Fin n → MvPolynomial (Fin m) R)
    (x : Fin m → R) :
    MvPolynomial.eval x (MvPolynomial.bind₁ Q P) = MvPolynomial.eval (fun i => MvPolynomial.eval x (Q i)) P :=
  MvPolynomial.aeval_bind₁ x Q P

/-- A tuple of polynomials pulls semialgebraic sets back to semialgebraic sets. -/
theorem preimage_polynomialMap {A : Set (Fin n → R)} (hA : IsSemialgebraic A)
    (Q : Fin n → MvPolynomial (Fin m) R) :
    IsSemialgebraic ((fun x i => MvPolynomial.eval x (Q i)) ⁻¹' A) := by
  induction hA with
  | univ => simpa only [preimage_univ] using (IsSemialgebraic.univ (R := R) (n := m))
  | zero P =>
    simpa only [preimage_setOf_eq, eval_bind] using IsSemialgebraic.zero (MvPolynomial.bind₁ Q P)
  | positive P =>
    simpa only [preimage_setOf_eq, eval_bind] using IsSemialgebraic.positive (MvPolynomial.bind₁ Q P)
  | compl _ ih => exact ih.compl
  | union _ _ ihA ihB => exact ihA.union ihB

/-- Products in concatenated Euclidean coordinates preserve semialgebraicity. -/
theorem prod {A : Set (Fin m → R)} {B : Set (Fin n → R)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) :
    IsSemialgebraic {z : Fin (m + n) → R |
      (fun i => z (Fin.castAdd n i)) ∈ A ∧ (fun i => z (Fin.natAdd m i)) ∈ B} := by
  simpa only [MvPolynomial.eval_X] using
    (hA.preimage_polynomialMap (fun i => MvPolynomial.X (Fin.castAdd n i))).inter
      (hB.preimage_polynomialMap (fun i => MvPolynomial.X (Fin.natAdd m i)))

end IsSemialgebraic

/-- Evaluation of a fixed multivariate polynomial at definable coordinates. -/
theorem OMinStructure.definableMap_mvPolynomialEval (S : OMinStructure) {X : Type} [RnEncoding X] {n : ℕ}
    {D : Set X} (hD : DefinableSetOf S.Definable D) {f : X → Rn n} (hf : S.DefinableMap D f)
    (P : MvPolynomial (Fin n) ℝ) : S.DefinableMap D (fun x => MvPolynomial.eval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using S.definable_const D a hD
  | add P Q hP hQ =>
    simpa only [MvPolynomial.eval_add] using OMinStructure.definableMap_add hP hQ
  | mul_X P i hP =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      OMinStructure.definableMap_mul hP (S.definableMap_coordinate hf i)

/-- Coste, Exercise 1.7. Every real semialgebraic set is definable. -/
theorem IsSemialgebraic.definable {n : ℕ} {A : Set (Rn n)} (hA : IsSemialgebraic A) (S : OMinStructure) :
    S.Definable A := by
  have hEval (P : MvPolynomial (Fin n) ℝ) :
      S.DefinableMap (Set.univ : Set (Rn n)) (fun x => MvPolynomial.eval x P) := by
    have hId : S.DefinableMap (Set.univ : Set (Rn n)) (id : Rn n → Rn n) :=
      S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
    exact S.definableMap_mvPolynomialEval (D := (Set.univ : Set (Rn n))) S.definable_univ hId P
  have hZero : S.DefinableMap (Set.univ : Set (Rn n)) (fun _ => (0 : ℝ)) :=
    S.definable_const Set.univ 0 S.definable_univ
  induction hA with
  | univ => exact S.definable_univ
  | zero P =>
    simpa only [mem_univ, true_and] using S.definable_eq_of_definableMaps (hEval P) hZero
  | positive P =>
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps hZero (hEval P)
  | compl _ ih => exact S.definable_compl ih
  | union _ _ ihA ihB => exact S.definable_union ihA ihB

private theorem exists_univariate_eval (P : MvPolynomial (Fin 1) ℝ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = MvPolynomial.eval (scalarToRn1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, fun x => by rw [Polynomial.eval_add, hp, hq, MvPolynomial.eval_add]⟩
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    exact ⟨p * Polynomial.X, fun x => by
      rw [Polynomial.eval_mul, Polynomial.eval_X, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rfl⟩

private theorem finite_frontier_eval_zero (p : Polynomial ℝ) :
    (frontier {x : ℝ | p.eval x = 0}).Finite := by
  by_cases hp : p = 0
  · subst p
    have h : {x : ℝ | (0 : Polynomial ℝ).eval x = 0} = univ := by ext x; simp
    rw [h, frontier_univ]
    exact finite_empty
  · have hRoots : ({x : ℝ | p.eval x = 0} : Set ℝ).Finite := Polynomial.finite_setOf_isRoot hp
    exact hRoots.subset (frontier_subset_iff_isClosed.mpr hRoots.isClosed)

private theorem finite_frontier_eval_positive (p : Polynomial ℝ) :
    (frontier {x : ℝ | 0 < p.eval x}).Finite := by
  by_cases hp : p = 0
  · subst p
    have h : {x : ℝ | 0 < (0 : Polynomial ℝ).eval x} = ∅ := by ext x; simp
    rw [h, frontier_empty]
    exact finite_empty
  · have hRoots : ({x : ℝ | p.eval x = 0} : Set ℝ).Finite := Polynomial.finite_setOf_isRoot hp
    apply hRoots.subset
    intro x hx
    exact (frontier_lt_subset_eq continuous_const p.continuous hx).symm

/-- The frontier of every semialgebraic subset of the real line is finite. -/
theorem IsSemialgebraic.finite_frontier_line {A : Set (Rn 1)} (hA : IsSemialgebraic A) :
    (frontier (scalarToRn1 ⁻¹' A)).Finite := by
  induction hA with
  | univ => simpa only [preimage_univ, frontier_univ] using (finite_empty : (∅ : Set ℝ).Finite)
  | zero P =>
    obtain ⟨p, hp⟩ := exists_univariate_eval P
    simpa only [preimage_setOf_eq, hp] using finite_frontier_eval_zero p
  | positive P =>
    obtain ⟨p, hp⟩ := exists_univariate_eval P
    simpa only [preimage_setOf_eq, hp] using finite_frontier_eval_positive p
  | compl _ ih => simpa only [preimage_compl, frontier_compl] using ih
  | union _ _ ihA ihB =>
    rw [preimage_union]
    exact (ihA.union ihB).subset ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))

/-- The one-dimensional o-minimality condition for real semialgebraic sets. -/
theorem IsSemialgebraic.finite_or_contains_interval {A : Set (Rn 1)} (hA : IsSemialgebraic A) :
    (scalarToRn1 ⁻¹' A).Finite ∨ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ scalarToRn1 ⁻¹' A := by
  let B := scalarToRn1 ⁻¹' A
  by_cases hb : B ⊆ frontier B
  · exact Or.inl (hA.finite_frontier_line.subset hb)
  · obtain ⟨x, hx, hxb⟩ := not_subset.mp hb
    have hxInt : x ∈ interior B := by
      by_contra hn
      exact hxb ⟨subset_closure hx, hn⟩
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInt)
    exact Or.inr ⟨x - ε, x + ε, by linarith, Real.ball_eq_Ioo x ε ▸ hBall⟩

end LeanOMIN
