import LeanOMIN.Chapter2.ContinuityLocus
import LeanOMIN.Chapter2.GoodFiberDensity
import LeanOMIN.Chapter2.LineDecomposition
import LeanOMIN.Chapter2.LowDimensionalContinuity

open Set

namespace LeanOMIN

/-- Decompose the line by a definable map's continuity locus. A full-dimensional
cell meets that locus by Coste 2.2, and a zero-dimensional cell is a singleton. -/
theorem OMinStructure.piecewiseContinuity_one_of_decomposition (S : OMinStructure)
    [DefinableRealField S] (hcontinuity : S.OpenSubsetContinuity 1)
    (hdecompose : ∀ sets : List (Set (Rn 1)), (∀ A ∈ sets, S.Definable A) →
      ∃ D : CdcdOf S.Definable 1, D.AdaptedTo sets ∧ ∀ c ∈ D.cells, IsCylindricalCell S c)
    {A : Set (Rn 1)} {f : Rn 1 → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    ∃ D : CdcdOf S.Definable 1, D.AdaptedTo [A] ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier := by
  let C := {x ∈ A | ContinuousWithinAt f A x}
  have hC : S.Definable C := S.definableContinuousWithinAtLocus hf
  obtain ⟨D, hadapt, hCells⟩ := hdecompose [A, C] (by
    intro B hB
    simp at hB
    rcases hB with rfl | rfl
    · exact hA
    · exact hC)
  have hAdaptA : D.AdaptedTo [A] := by
    intro B hB
    have hEq : B = A := by simpa using hB
    subst B
    exact hadapt A (by simp)
  refine ⟨D, hAdaptA, hCells, ?_⟩
  intro c hc hsub
  rcases (hCells c hc).dimension_dichotomy with ⟨_, hopen⟩ | ⟨hdim, _⟩
  · have hfc := S.definable_restrict hsub c.definable hf
    obtain ⟨U, hU, _, hUopen, ⟨x, hx⟩, hcont⟩ :=
      hcontinuity c.definable hfc hopen c.isConnected.1
    have hxC : x ∈ C := ⟨hsub (hU hx),
      ((hcont x hx).continuousAt (hUopen.mem_nhds hx)).continuousWithinAt⟩
    have hcC : c.carrier ⊆ C := (hadapt C (by simp) c hc).resolve_right
      (fun hdis => Set.disjoint_left.mp hdis (hU hx) hxC)
    exact fun y hy => ((hcC hy).2).mono hsub
  · obtain ⟨x, hx⟩ := c.isConnected.1
    have hsingle := c.subsingleton_of_dimension_zero (Nat.lt_one_iff.mp hdim)
    exact continuousOn_const.congr fun y hy => congrArg f (hsingle hy hx)

/-- Coste 2.12 in dimension one with recursively constructed cylindrical cells. -/
theorem OMinStructure.piecewiseContinuity_one (S : OMinStructure) [DefinableRealField S]
    {A : Set (Rn 1)} {f : Rn 1 → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    ∃ D : CdcdOf S.Definable 1, D.AdaptedTo [A] ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier :=
  S.piecewiseContinuity_one_of_decomposition S.openSubsetContinuity_one S.cellDecomposition_one hA hf

end LeanOMIN
