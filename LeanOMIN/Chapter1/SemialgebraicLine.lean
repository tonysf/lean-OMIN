import LeanOMIN.Chapter1.SemialgebraicSets
import LeanOMIN.Chapter2.LineDecomposition

open Set

namespace LeanOMIN

/-- Each real semialgebraic line set has a finite point and interval decomposition. -/
theorem IsSemialgebraic.isFiniteUnionOfIntervalsAndPoints {A : Set (Rn 1)} (hA : IsSemialgebraic A) :
    IsFiniteUnionOfIntervalsAndPoints (scalarToRn1 ⁻¹' A) :=
  isFiniteUnionOfIntervalsAndPoints_of_finite_frontier hA.finite_frontier_line

private theorem semialgebraic_scalarSingleton (a : ℝ) :
    IsSemialgebraic (rn1ToScalar ⁻¹' {a}) := by
  change IsSemialgebraic {x : Rn 1 | x 0 = a}
  convert IsSemialgebraic.zero (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a) using 1
  ext x
  simp [MvPolynomial.eval_sub, sub_eq_zero]

private theorem semialgebraic_scalarIio (a : ℝ) :
    IsSemialgebraic (rn1ToScalar ⁻¹' Iio a) := by
  change IsSemialgebraic {x : Rn 1 | x 0 < a}
  convert IsSemialgebraic.positive (MvPolynomial.C a - MvPolynomial.X (0 : Fin 1)) using 1
  ext x
  simp [MvPolynomial.eval_sub, sub_pos]

private theorem semialgebraic_scalarIoi (a : ℝ) :
    IsSemialgebraic (rn1ToScalar ⁻¹' Ioi a) := by
  change IsSemialgebraic {x : Rn 1 | a < x 0}
  convert IsSemialgebraic.positive (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a) using 1
  ext x
  simp [MvPolynomial.eval_sub, sub_pos]

/-- Points, intervals, and finite unions of them are semialgebraic. -/
theorem IsFiniteUnionOfIntervalsAndPoints.isSemialgebraic_line {B : Set ℝ}
    (hB : IsFiniteUnionOfIntervalsAndPoints B) : IsSemialgebraic (rn1ToScalar ⁻¹' B) := by
  obtain ⟨pieces, rfl, hPieces⟩ := hB
  induction pieces with
  | nil =>
    simpa only [List.foldr_nil, preimage_empty, compl_univ] using
      (IsSemialgebraic.univ (R := ℝ) (n := 1)).compl
  | cons P L ih =>
    have hP : IsSemialgebraic (rn1ToScalar ⁻¹' P) := by
      rcases hPieces P List.mem_cons_self with ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩ | ⟨b, rfl⟩ |
          ⟨a, rfl⟩ | rfl
      · exact semialgebraic_scalarSingleton a
      · exact (semialgebraic_scalarIoi a).inter (semialgebraic_scalarIio b)
      · exact semialgebraic_scalarIio b
      · exact semialgebraic_scalarIoi a
      · simpa only [preimage_univ] using (IsSemialgebraic.univ (R := ℝ) (n := 1))
    rw [List.foldr_cons, preimage_union]
    exact hP.union (ih fun Q hQ => hPieces Q (List.mem_cons_of_mem _ hQ))

/-- The semialgebraic subsets of the real line are exactly the finite unions
of points and open intervals, allowing unbounded intervals. -/
theorem isSemialgebraic_line_iff {A : Set (Rn 1)} :
    IsSemialgebraic A ↔ IsFiniteUnionOfIntervalsAndPoints (scalarToRn1 ⁻¹' A) := by
  refine ⟨IsSemialgebraic.isFiniteUnionOfIntervalsAndPoints, fun h => ?_⟩
  have he : rn1ToScalar ⁻¹' (scalarToRn1 ⁻¹' A) = A := by
    ext x
    change scalarToRn1 (rn1ToScalar x) ∈ A ↔ x ∈ A
    rw [scalarToRn1_rn1ToScalar]
  exact he ▸ h.isSemialgebraic_line

end LeanOMIN
