import LeanOMIN.Chapter2.Chapter2Induction
import Mathlib.Topology.LocallyClosed

open Set Filter Topology

namespace LeanOMIN

private theorem isLocallyClosed_of_locallyCompactSubtype {X : Type*} [TopologicalSpace X]
    [T2Space X] {A : Set X} [LocallyCompactSpace A] : IsLocallyClosed A := by
  apply ((isLocallyClosed_tfae A).out 0 3).mpr
  intro x hx
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : A)
  rw [nhds_subtype] at hKn
  obtain ⟨V, hV, hVK⟩ := Filter.mem_comap.mp hKn
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
  have hClosed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hUK : U ∩ A ⊆ Subtype.val '' K := by
    rintro y ⟨hyU, hyA⟩
    exact ⟨⟨y, hyA⟩, hVK (hUV hyU), rfl⟩
  refine ⟨U, hxU, hU, hU.inter_closure.trans ((closure_minimal hUK hClosed).trans ?_)⟩
  rintro _ ⟨y, _, rfl⟩
  exact y.property

/-- Coste, Exercise 3.8(1). The locally compact Euclidean model makes the cell
locally closed in its ambient space. -/
theorem CellOf.isLocallyClosed {Def : ∀ {n : ℕ}, Set (Rn n) → Prop} {n : ℕ}
    (c : CellOf Def n) : IsLocallyClosed c.carrier := by
  letI : LocallyCompactSpace c.carrier := c.homeomorph.locallyCompactSpace_iff.mpr inferInstance
  exact isLocallyClosed_of_locallyCompactSubtype

/-- Coste, Exercise 3.8(2). Every definable set is a finite union of locally
closed definable sets. -/
theorem OMinStructure.exists_locallyClosed_pieces (S : OMinStructure) [DefinableRealField S]
    {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    ∃ pieces : List (Set (Rn n)), (∀ C ∈ pieces, S.Definable C ∧ IsLocallyClosed C) ∧
      A = ⋃₀ {C | C ∈ pieces} := by
  classical
  obtain ⟨D, hAdapt, _⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
  let cells := D.cells.filter (fun c => decide (c.carrier ⊆ A))
  let pieces := cells.map CellOf.carrier
  refine ⟨pieces, ?_, ?_⟩
  · intro C hC
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨c.definable, c.isLocallyClosed⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := D.cover x
      have hSub : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
        (fun hdis => disjoint_left.mp hdis hxc hx)
      have hc' : c ∈ cells := List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩
      exact mem_sUnion.mpr ⟨c.carrier, List.mem_map.mpr ⟨c, hc', rfl⟩, hxc⟩
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact (of_decide_eq_true (List.mem_filter.mp hc).2 : c.carrier ⊆ A) hxC

end LeanOMIN
