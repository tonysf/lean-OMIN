import LeanOMIN.Chapter4.LineReparameterization
import LeanOMIN.Chapter4.ProjectedTriangulation

open Set Geometry

namespace LeanOMIN

/-- Coste 4.8 in a fixed number of coordinates after the parameter. -/
def OMinStructure.HasReparameterizedTriangulation (S : OMinStructure) (n : ℕ) : Prop :=
  S.HasTriangulationOverLine (n := n) (fun x => ∀ j, ∃ q : ℚ, (q : ℝ) = x j)
    (fun τ : ℝ ≃o ℝ => τ) (fun τ =>
      S.DefinableMap (univ : Set ℝ) τ ∧ S.DefinableMap (univ : Set ℝ) τ.symm)

private theorem OMinStructure.hasReparameterizedTriangulation_zero (S : OMinStructure) :
    S.HasReparameterizedTriangulation 0 := by
  intro A hA hCompact sets hSets
  obtain ⟨τ, hτ, hτInv, T, hFirst⟩ := S.exists_definableTriangulation_one_reparameterized
    hA hCompact sets (fun B hB => (hSets B hB).1) (fun B hB => (hSets B hB).2)
    (fun q hq => S.exists_lineOrderIso_of_breakpoints q hq)
  exact ⟨τ, ⟨hτ, hτInv⟩, T, hFirst⟩

private theorem OMinStructure.hasReparameterizedTriangulation_succ (S : OMinStructure) {n : ℕ}
    (hInd : S.HasReparameterizedTriangulation n) : S.HasReparameterizedTriangulation (n + 1) := by
  apply S.hasTriangulationOverLine_succ (n := n) _ _ hInd
  intro K hRat s q j
  refine Fin.addCases (m := 1 + n) (n := 1) ?_ ?_ j
  · intro j
    rw [appendRealLinearEquiv_apply, Fin.append_left]
    exact s.centroid_rational hRat j
  · intro j
    exact ⟨q, by simp only [appendRealLinearEquiv_apply, Fin.append_right, scalarToRn1]⟩

/-- A rational triangulation after changing the parameter coordinate by a
definable increasing homeomorphism of the line. -/
theorem OMinStructure.hasReparameterizedTriangulation (S : OMinStructure) (n : ℕ) :
    S.HasReparameterizedTriangulation n := by
  induction n with
  | zero => exact S.hasReparameterizedTriangulation_zero
  | succ n ih => exact S.hasReparameterizedTriangulation_succ ih

/-- Coste, Proposition 4.8. The vertices can all be rational if the first
coordinate is allowed a single definable reparameterization of the line. -/
theorem OMinStructure.exists_reparameterizedTriangulation (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} (hA : S.Definable A) (hClosed : IsClosed A) (hBound : Bornology.IsBounded A)
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ B ∈ sets, S.Definable B) (hSub : ∀ B ∈ sets, B ⊆ A) :
    ∃ τ : ℝ ≃o ℝ, S.DefinableMap (univ : Set ℝ) τ ∧ S.DefinableMap (univ : Set ℝ) τ.symm ∧
      ∃ T : DefinableTriangulation S A sets,
        EqOn (fun z => τ (T.map z 0)) (fun z => z 0) T.complex.space := by
  obtain ⟨τ, ⟨hτ, hInv⟩, T, hFirst⟩ := S.hasReparameterizedTriangulation n hA
    (Metric.isCompact_of_isClosed_isBounded hClosed hBound) sets (fun B hB => ⟨hSets B hB, hSub B hB⟩)
  exact ⟨τ, hτ, hInv, T, hFirst⟩

end LeanOMIN
