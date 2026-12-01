import LeanOMIN.Chapter1.SemialgebraicStructure
import LeanOMIN.Chapter5.AlgebraicEmbeddingTypes

/-!
# Finitely many semialgebraic embedding types

Coste's bounded-degree finiteness theorem specializes to semialgebraic
ambient homeomorphisms using the o-minimal structure of the real field.
-/

open Set

namespace LeanOMIN

/-- Coste 5.26 for semialgebraic ambient homeomorphisms, from projection closure. -/
theorem exists_finite_semialgebraicTypes_of_projection (hProj : SemialgebraicProjectionClosed)
    (n d : ℕ) :
    ∃ Q : Set (Set (Rn n)), Q.Finite ∧
      ∀ ps : List (MvPolynomial (Fin n) ℝ), (∀ P ∈ ps, P.totalDegree ≤ d) →
        ∃ V ∈ Q, ∃ h : Rn n ≃ₜ Rn n,
          IsSemialgebraic (graphCell univ h) ∧ IsSemialgebraic (graphCell univ h.symm) ∧
            h '' V = polynomialSystemZeroSet ps := by
  obtain ⟨Q, hQ, hrep⟩ := (OMinStructure.semialgebraicOfProjection hProj).hasFiniteAlgebraicEmbeddingTypes n d
  refine ⟨Q, hQ, fun ps hps => ?_⟩
  obtain ⟨V, hV, e, he⟩ := hrep ps hps
  let eu := Homeomorph.Set.univ (Rn n)
  let h := (eu.symm.trans e.toHomeomorph).trans eu
  exact ⟨V, hV, h, e.definable_forward, e.definable_inverse, he⟩

/-- Coste 5.26. At fixed ambient dimension and degree, algebraic sets have
finitely many embedding types under semialgebraic ambient homeomorphism. -/
theorem exists_finite_semialgebraicTypes_algebraicSets (n d : ℕ) :
    ∃ Q : Set (Set (Rn n)), Q.Finite ∧
      ∀ ps : List (MvPolynomial (Fin n) ℝ), (∀ P ∈ ps, P.totalDegree ≤ d) →
        ∃ V ∈ Q, ∃ h : Rn n ≃ₜ Rn n,
          IsSemialgebraic (graphCell univ h) ∧ IsSemialgebraic (graphCell univ h.symm) ∧
            h '' V = polynomialSystemZeroSet ps :=
  exists_finite_semialgebraicTypes_of_projection semialgebraicProjectionClosed n d

end LeanOMIN
