import LeanOMIN.Chapter4.TriangulationStep

open Set

namespace LeanOMIN

/-- Coste's triangulation induction, including the shear that makes the
frontier fibers finite and the transport back to the original coordinates. -/
theorem OMinStructure.hasDefinableTriangulation_succ (S : OMinStructure) {n : ℕ}
    (hInd : S.HasDefinableTriangulation n) : S.HasDefinableTriangulation (n + 1) := by
  intro A hA hCompact sets hSets
  obtain ⟨p, _, hF, hFinite, hProj, D, ⟨T⟩⟩ :=
    S.exists_shearedBaseTriangulation hInd hA hCompact sets hSets
  let e := polynomialShearHomeomorph p
  let A' := polynomialShear p '' A
  let sets' := sets.map (fun B => polynomialShear p '' B)
  have hA' : S.Definable A' :=
    S.definable_image (S.definable_restrict (subset_univ A) hA (S.definableMap_polynomialShear p))
  have hCompact' : IsCompact A' := hCompact.image e.continuous
  have hSub' : ∀ B ∈ sets', B ⊆ A' := by
    intro B hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    exact image_mono (hSets X hX).2
  have hFrontier : frontier A' ⊆ ambientFrontierUnion ((A :: sets).map fun B => polynomialShear p '' B) :=
    frontier_subset_ambientFrontierUnion (List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨U⟩ := D.exists_liftedTriangulation hA' hCompact' sets' hSub' hFrontier hF hFinite hProj T
  have hInv : S.DefinableMap A' (polynomialShear p).symm :=
    S.definable_restrict (subset_univ A') hA' (S.definableMap_polynomialShear_symm p)
  have hImage (B : Set (Rn (n + 1))) : (polynomialShear p).symm '' ((polynomialShear p) '' B) = B := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [Equiv.symm_apply_apply] using hz
    · intro hx
      exact ⟨polynomialShear p x, mem_image_of_mem _ hx, (polynomialShear p).symm_apply_apply x⟩
  have hBij : BijOn (polynomialShear p).symm A' A :=
    ⟨fun _ h => hImage A ▸ mem_image_of_mem _ h, (polynomialShear p).symm.injective.injOn,
      fun _ h => (hImage A).symm ▸ h⟩
  apply U.transport hInv e.symm.continuous.continuousOn hBij
  intro B hB
  exact ⟨polynomialShear p '' B, List.mem_map_of_mem hB, (hImage B).symm⟩

/-- Every compact definable set has a finite rational definable triangulation
compatible with any finite list of its definable subsets. -/
theorem OMinStructure.hasDefinableTriangulation (S : OMinStructure) (n : ℕ) :
    S.HasDefinableTriangulation n := by
  induction n with
  | zero => exact S.hasDefinableTriangulation_zero
  | succ n ih => exact S.hasDefinableTriangulation_succ ih

/-- Coste, Theorem 4.4. -/
theorem OMinStructure.exists_definableTriangulation (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hClosed : IsClosed A) (hBounded : Bornology.IsBounded A)
    (sets : List (Set (Rn n))) (hSets : ∀ B ∈ sets, S.Definable B) (hSub : ∀ B ∈ sets, B ⊆ A) :
    Nonempty (DefinableTriangulation S A sets) :=
  S.hasDefinableTriangulation n hA (Metric.isCompact_of_isClosed_isBounded hClosed hBounded) sets
    (fun B hB => ⟨hSets B hB, hSub B hB⟩)

end LeanOMIN
