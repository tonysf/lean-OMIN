import LeanOMIN.Chapter5.LowDimensionalHardt
import LeanOMIN.Chapter5.TypeDimension

open Set
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

/-- A finite definable partition of a large set contains a large piece. -/
theorem IsDefinablePartition.exists_large_piece {S : OMinStructure} {m : ℕ}
    {B : Set (Rn m)} {P : Set (Set (Rn m))} (hP : IsDefinablePartition S B P)
    (p : DefinableType S m) (hB : p.large B) : ∃ C ∈ P, p.large C := by
  have hBdef := p.large_definable hB
  let Q := insert Bᶜ P
  have hCover : ⋃₀ Q = univ := by
    change ⋃₀ (insert Bᶜ P) = univ
    rw [sUnion_insert, hP.cover, compl_union_self]
  have hDef (C : Set (Rn m)) (hC : C ∈ Q) : S.Definable C := by
    rcases mem_insert_iff.mp hC with rfl | hC
    · exact S.definable_compl hBdef
    · exact hP.definable C hC
  obtain ⟨C, hC, hCLarge⟩ := p.exists_large_of_finite_cover (hP.finite.insert _) hCover hDef
  rcases mem_insert_iff.mp hC with rfl | hC
  · exact ((p.large_compl_iff hBdef).mp hCLarge hB).elim
  · exact ⟨C, hC, hCLarge⟩

/-- A type of intrinsic dimension at most one has a compatible trivialization
on one of its large definable sets. -/
theorem OMinStructure.exists_trivialization_near_lowDimensional_type (S : OMinStructure) {m n : ℕ}
    {ι : Type*} [Finite ι] (p : DefinableType S m) (hDim : p.dim ≤ 1)
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ C, p.large C ∧ Nonempty (DefinableFamilyTrivialization S X Y C) := by
  obtain ⟨B, hB, hDimB⟩ := p.exists_large_dim_eq
  have hBdim : S.dim B ≤ (1 : WithBot ℕ) := hDimB.trans_le (WithBot.coe_le_coe.mpr hDim)
  obtain ⟨P, hP, hPieces⟩ := S.exists_hardt_partition_of_dim_le_one (p.large_definable hB) hBdim hX hY
  obtain ⟨C, hC, hCLarge⟩ := hP.exists_large_piece p hB
  exact ⟨C, hCLarge, hPieces C hC⟩

/-- The compatible generic triangulation hypothesis holds at every type of
intrinsic dimension at most one, in arbitrary ambient dimensions. -/
theorem DefinableType.hasCompatibleGenericTriangulation_of_dim_le_one {S : OMinStructure} {m n : ℕ}
    {ι : Type*} [Finite ι] (p : DefinableType S m) (hDim : p.dim ≤ 1)
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hClosed : IsClosed (p.fiber X)) (hBound : HasCoordinateBound (p.fiber X)) :
    p.HasCompatibleGenericTriangulation X Y := by
  obtain ⟨C, hC, ⟨T⟩⟩ := S.exists_trivialization_near_lowDimensional_type p hDim hX hY
  exact T.hasCompatibleGenericTriangulation p hC hX hClosed hBound

end LeanOMIN
