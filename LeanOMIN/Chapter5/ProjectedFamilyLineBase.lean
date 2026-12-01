import LeanOMIN.Chapter5.ProjectedFamilyMap
import LeanOMIN.Chapter5.GenericLineTriangulation

open Set Function

namespace LeanOMIN

/-- The first coordinate on a line family is trivialized by the same chart
of the entire range. This is the base case of projected family triviality. -/
theorem OMinStructure.exists_firstCoordinateTrivialization_zero_fiber_near_type (S : OMinStructure)
    {m : ℕ} {ι : Type*} [Finite ι] (p : DefinableType S m)
    {X : Set (Rn m × Rn 1)} {Y : ι → Set (Rn m × Rn 1)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ C, p.large C ∧ ∃ T : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap (n := 0) hX) Y C,
      EqOn T.modelFunction (fun z => (splitAtEquiv 1 0 z).1) T.domain.model := by
  obtain ⟨C, hC, T, H, hBase, hAgree⟩ := S.exists_lineFiberTrivialization_with_range_near_type p hX hY
  let g (z : Rn 1) := (splitAtEquiv 1 0 z).1
  have hId (z : Rn 1) : g z = z := by
    funext j
    change z (Fin.castAdd 0 j) = z j
    exact congrArg z (Fin.ext rfl)
  let U : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap (n := 0) hX) Y C := {
    domain := T
    modelFunction := g
    definable_modelFunction := S.definableMap_coordinateEmbedding (Fin.castAddEmb 0) T.definable_model
    rangeHomeomorph := H
    range_preserves_base := hBase
    commutes := fun q hq => by
      change g (T.homeomorph.forward q).2 = (H.forward (q.1, g q.2)).2
      rw [hId, hId, hAgree hq, Prod.mk.eta] }
  exact ⟨C, hC, U, fun _ _ => rfl⟩

end LeanOMIN
