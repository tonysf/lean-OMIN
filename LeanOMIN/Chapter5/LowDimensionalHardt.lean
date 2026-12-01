import LeanOMIN.Chapter5.HardtChartTransport
import LeanOMIN.Chapter5.GenericLineTriangulation

open Set Function

namespace LeanOMIN

private theorem exists_trivialization_partition_over_lineChart (S : OMinStructure) {m n : ℕ}
    {ι : Type*} [Finite ι] {B : Set (Rn m)}
    (e : DefinableHomeomorph S (univ : Set (Rn 1)) B)
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S B P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) := by
  have hX' := S.definable_pullbackFamilyBase e.definable_forward hX
  have hY' (i : ι) := S.definable_pullbackFamilyBase e.definable_forward (hY i)
  obtain ⟨P, hP, hPieces⟩ := S.exists_trivialization_partition_of_type_local hX'
    (fun p => S.exists_lineBaseTrivialization_near_type p hX' hY')
  refine ⟨_, hP.image_baseChart e, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨T⟩ := hPieces C hC
  exact ⟨DefinableFamilyTrivialization.transportBaseChart e hX (hP.definable C hC) T⟩

/-- Hardt triviality over a definable parameter set of dimension at most one,
with arbitrary ambient dimensions and finitely many compatible subfamilies. -/
theorem OMinStructure.exists_hardt_partition_of_dim_le_one (S : OMinStructure) {m n : ℕ}
    {ι : Type*} [Finite ι] {B : Set (Rn m)} (hB : S.Definable B) (hDim : S.dim B ≤ (1 : WithBot ℕ))
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S B P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) := by
  classical
  obtain ⟨D, hAdapt, hCells⟩ := (S.hasSharedPrefixCellDecomposition m).toRecursive [B] (by simpa using hB)
  let C₀ (i : Fin D.cells.length) := (D.cells.get i).carrier ∩ B
  have hEach (i : Fin D.cells.length) :
      ∃ Q : Set (Set (Rn m)), IsDefinablePartition S (C₀ i) Q ∧
        ∀ C ∈ Q, Nonempty (DefinableFamilyTrivialization S X Y C) := by
    let c := D.cells.get i
    have hc : c ∈ D.cells := List.get_mem _ _
    have hCyl := hCells c hc
    change ∃ Q, IsDefinablePartition S (c.carrier ∩ B) Q ∧
      ∀ C ∈ Q, Nonempty (DefinableFamilyTrivialization S X Y C)
    rcases hAdapt B (by simp) c hc with hSub | hDisj
    · rw [inter_eq_left.mpr hSub]
      have hcDim : c.shape.dim ≤ 1 := WithBot.coe_le_coe.mp
        (hCyl.dim_eq.symm.trans_le ((S.dim_mono hSub).trans hDim))
      by_cases hZero : c.shape.dim = 0
      · obtain ⟨a, ha⟩ := c.isConnected.nonempty
        have he : c.carrier = {a} := eq_singleton_iff_unique_mem.mpr
          ⟨ha, fun x hx => c.subsingleton_of_dimension_zero hZero hx ha⟩
        rw [he]
        refine ⟨{{a}}, ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, sUnion_singleton _, ?_, ?_⟩, ?_⟩
        · rintro _ rfl
          exact S.definable_singleton a
        · rintro _ rfl
          exact singleton_nonempty a
        · rintro _ rfl
          exact ⟨DefinableFamilyTrivialization.singleton S a hX hY⟩
      · have hOne : c.shape.dim = 1 := by omega
        obtain ⟨f, g, hfDef, hfCont, hgDef, hgCont, hBij, hInv⟩ :=
          hCyl.exists_definableContinuousBijectionWithInverse
        have hChart : Nonempty (DefinableHomeomorph S (univ : Set (Rn c.shape.dim)) c.carrier) :=
          ⟨⟨f, g, hBij.mapsTo, mapsTo_univ _ _, hInv, hfDef, hgDef, hfCont.continuousOn, hgCont⟩⟩
        rw [hOne] at hChart
        obtain ⟨e⟩ := hChart
        exact exists_trivialization_partition_over_lineChart S e hX hY
    · rw [hDisj.inter_eq]
      exact ⟨∅, ⟨finite_empty, pairwiseDisjoint_empty, by simp, by simp, by simp⟩, by simp⟩
  choose Q hQ hTriv using hEach
  refine ⟨⋃ i, Q i, ⟨finite_iUnion (fun i => (hQ i).finite), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro C hC E hE hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    obtain ⟨j, hj⟩ := mem_iUnion.mp hE
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (D.disjoint.rel_get_of_lt hij).mono (fun x hx => ((hQ i).subset hi hx).1)
        (fun x hx => ((hQ j).subset hj hx).1)
    · exact (hQ i).disjoint hi hj hne
    · exact (D.disjoint.rel_get_of_lt hji).symm.mono (fun x hx => ((hQ i).subset hi hx).1)
        (fun x hx => ((hQ j).subset hj hx).1)
  · ext x
    constructor
    · rintro ⟨C, hC, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hC
      exact ((hQ i).subset hi hx).2
    · intro hx
      obtain ⟨c, hc, hxc⟩ := D.cover x
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
      have hxC : x ∈ C₀ i := ⟨hxc, hx⟩
      rw [← (hQ i).cover] at hxC
      obtain ⟨E, hE, hxE⟩ := hxC
      exact ⟨E, mem_iUnion.mpr ⟨i, hE⟩, hxE⟩
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    exact (hQ i).definable C hi
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    exact (hQ i).nonempty C hi
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    exact hTriv i C hi

end LeanOMIN
