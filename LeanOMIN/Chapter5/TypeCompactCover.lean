import LeanOMIN.Chapter3.FiniteDimensionUnion
import LeanOMIN.Chapter5.TypeSpace

/-!
# From type-local properties to finite definable partitions

A definable set belonging to each type supplies a basic clopen neighborhood.
Compactness gives a finite real cover, which is refined to a definable partition.
-/

open Set

namespace LeanOMIN

/-- A finite partition of a coordinate set by nonempty definable sets. -/
structure IsDefinablePartition (S : OMinStructure) {m : ℕ} (A : Set (Rn m))
    (P : Set (Set (Rn m))) : Prop where
  finite : P.Finite
  disjoint : P.PairwiseDisjoint id
  cover : ⋃₀ P = A
  definable : ∀ C ∈ P, S.Definable C
  nonempty : ∀ C ∈ P, C.Nonempty

namespace IsDefinablePartition

variable {S : OMinStructure} {m : ℕ} {A : Set (Rn m)} {P : Set (Set (Rn m))}

theorem subset (hP : IsDefinablePartition S A P) {C : Set (Rn m)} (hC : C ∈ P) : C ⊆ A :=
  fun _ hx => hP.cover ▸ mem_sUnion_of_mem hx hC

end IsDefinablePartition

/-- Refine a finite definable cover by taking successive differences. -/
theorem OMinStructure.exists_partition_subordinate_finset (S : OMinStructure) {m : ℕ}
    {ι : Type*} (I : Finset ι) (A : ι → Set (Rn m)) (hA : ∀ i ∈ I, S.Definable (A i)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S (⋃ i ∈ I, A i) P ∧
      ∀ C ∈ P, ∃ i ∈ I, C ⊆ A i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨∅, ?_, by simp⟩
      exact ⟨finite_empty, pairwiseDisjoint_empty, by simp, by simp, by simp⟩
  | insert i I hi ih =>
      have hTail j (hj : j ∈ I) := hA j (Finset.mem_insert_of_mem hj)
      obtain ⟨P, hP, hSub⟩ := ih hTail
      let B := A i \ ⋃₀ P
      have hB : S.Definable B := S.definable_inter (hA i (Finset.mem_insert_self _ _))
        (S.definable_compl (hP.cover.symm ▸ S.definable_biUnion_finite I.finite_toSet hTail))
      have hUnion : B ∪ ⋃₀ P = ⋃ j ∈ insert i I, A j := by
        rw [Finset.set_biUnion_insert, ← hP.cover]
        exact diff_union_self
      by_cases hNe : B.Nonempty
      · refine ⟨insert B P, ⟨hP.finite.insert _, ?_, (sUnion_insert B P).trans hUnion, ?_, ?_⟩, ?_⟩
        · apply hP.disjoint.insert
          intro C hC _
          exact disjoint_left.mpr fun x hx hxC => hx.2 (mem_sUnion_of_mem hxC hC)
        · intro C hC
          rcases mem_insert_iff.mp hC with rfl | hC
          · exact hB
          · exact hP.definable C hC
        · intro C hC
          rcases mem_insert_iff.mp hC with rfl | hC
          · exact hNe
          · exact hP.nonempty C hC
        · intro C hC
          rcases mem_insert_iff.mp hC with rfl | hC
          · exact ⟨i, Finset.mem_insert_self _ _, diff_subset⟩
          · obtain ⟨j, hj, hjSub⟩ := hSub C hC
            exact ⟨j, Finset.mem_insert_of_mem hj, hjSub⟩
      · rw [not_nonempty_iff_eq_empty.mp hNe, empty_union] at hUnion
        refine ⟨P, ⟨hP.finite, hP.disjoint, hUnion, hP.definable, hP.nonempty⟩, ?_⟩
        intro C hC
        obtain ⟨j, hj, hjSub⟩ := hSub C hC
        exact ⟨j, Finset.mem_insert_of_mem hj, hjSub⟩

/-- A property realized on a large set for every type, and preserved by
restriction to definable subsets, holds on each piece of a finite definable partition. -/
theorem OMinStructure.exists_partition_of_type_local (S : OMinStructure) {m : ℕ}
    {Good : Set (Rn m) → Prop}
    (hLocal : ∀ p : DefinableType S m, ∃ A, p.large A ∧ Good A)
    (hShrink : ∀ {A B}, Good A → S.Definable B → B ⊆ A → Good B) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧ ∀ C ∈ P, Good C := by
  classical
  choose A hA hGood using hLocal
  let E (p : DefinableType S m) : DefinableSet S m := ⟨A p, p.large_definable (hA p)⟩
  let U (p : DefinableType S m) := DefinableType.basicClopen (E p)
  have hCover : (univ : Set (DefinableType S m)) ⊆ ⋃ p, U p := by
    intro p _
    exact mem_iUnion_of_mem p ((DefinableType.mem_basicClopen_iff p (E p)).mpr (hA p))
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U
    (fun p => (DefinableType.isClopen_basicClopen (E p)).isOpen) hCover
  have hRealCover : ⋃ p ∈ I, A p = (univ : Set (Rn m)) := by
    apply eq_univ_of_forall
    intro x
    let p : DefinableType S m := DefinableType.principal S x
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp (hI (mem_univ p))
    have hX : x ∈ A q := (DefinableType.principal_large_iff x (E q).property).mp
      ((DefinableType.mem_basicClopen_iff p (E q)).mp hp)
    exact mem_iUnion₂.mpr ⟨q, hq, hX⟩
  obtain ⟨P, hP, hSub⟩ := S.exists_partition_subordinate_finset I A fun p _ => p.large_definable (hA p)
  refine ⟨P, hRealCover ▸ hP, ?_⟩
  intro C hC
  obtain ⟨p, _, hCp⟩ := hSub C hC
  exact hShrink (hGood p) (hP.definable C hC) hCp

end LeanOMIN
