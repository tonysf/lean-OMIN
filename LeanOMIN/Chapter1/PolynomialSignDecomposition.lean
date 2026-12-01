import LeanOMIN.Chapter1.SemialgebraicSets
import LeanOMIN.Chapter2.Chapter2Induction
import Mathlib.Data.Sign.Defs

open Set

namespace LeanOMIN

/-- Coste, Theorem 1.1, in an assumed o-minimal expansion of the real field.
The cells are definable in that expansion, and the same prefix decompositions
are used for every polynomial on the list. -/
theorem OMinStructure.exists_polynomialSignCompatible_decomposition (S : OMinStructure)
    {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) :
    ∃ D : CdcdOf S.Definable n, D.HasSharedPrefixes ∧ (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ c ∈ D.cells, ∀ P ∈ ps, ∀ x ∈ c.carrier, ∀ y ∈ c.carrier,
        SignType.sign (MvPolynomial.eval x P) = SignType.sign (MvPolynomial.eval y P) := by
  let pos (P : MvPolynomial (Fin n) ℝ) : Set (Rn n) := {x | 0 < MvPolynomial.eval x P}
  let zeros (P : MvPolynomial (Fin n) ℝ) : Set (Rn n) := {x | MvPolynomial.eval x P = 0}
  let sets := ps.map pos ++ ps.map zeros
  have hDef (B : Set (Rn n)) (hB : B ∈ sets) : S.Definable B := by
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨P, _, rfl⟩ := List.mem_map.mp hB
      exact (IsSemialgebraic.positive P).definable S
    · obtain ⟨P, _, rfl⟩ := List.mem_map.mp hB
      exact (IsSemialgebraic.zero P).definable S
  obtain ⟨D, hAdapt, hCells, hShared⟩ := S.hasSharedPrefixCellDecomposition n sets hDef
  refine ⟨D, hShared, hCells, fun c hc P hP x hx y hy => ?_⟩
  have hMem (B : Set (Rn n)) (hB : B ∈ sets) : x ∈ B ↔ y ∈ B := by
    rcases hAdapt B hB c hc with hSub | hDisjoint
    · exact iff_of_true (hSub hx) (hSub hy)
    · exact iff_of_false (disjoint_left.mp hDisjoint hx) (disjoint_left.mp hDisjoint hy)
  have hp : (0 < MvPolynomial.eval x P) ↔ (0 < MvPolynomial.eval y P) :=
    hMem (pos P) (List.mem_append_left _ (List.mem_map_of_mem hP))
  have hz : (MvPolynomial.eval x P = 0) ↔ (MvPolynomial.eval y P = 0) :=
    hMem (zeros P) (List.mem_append_right _ (List.mem_map_of_mem hP))
  rcases lt_trichotomy (MvPolynomial.eval x P) 0 with hneg | hzero | hpos
  · have hyNeg : MvPolynomial.eval y P < 0 := by
      apply lt_of_not_ge
      intro h
      rcases eq_or_lt_of_le h with he | hlt
      · exact hneg.ne (hz.mpr he.symm)
      · exact hneg.not_gt (hp.mpr hlt)
    rw [sign_neg hneg, sign_neg hyNeg]
  · rw [hzero, hz.mp hzero]
  · rw [sign_pos hpos, sign_pos (hp.mp hpos)]

end LeanOMIN
