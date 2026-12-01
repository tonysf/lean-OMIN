import LeanOMIN.Chapter5.FiniteFunctionTypes
import LeanOMIN.Chapter5.Hardt
import LeanOMIN.Chapter5.LowDimensionalTypeHardt

open Set Function

namespace LeanOMIN

namespace DefinableFamilyTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)} {C D : Set (Rn m)}

private def functionTrack (T : DefinableFamilyTrivialization S X Y C)
    (f : DefinableFamilyMap S X (FullLineFamily m)) (x : T.model) : Set (Rn m × Rn 1) :=
  rawGraph C (fun t => f.toFun (T.homeomorph.forward (t, x.val)))

private theorem definable_functionTrack (T : DefinableFamilyTrivialization S X Y C) (hC : S.Definable C)
    (x : T.model) : DefinableSetOf S.Definable (T.functionTrack f x) := by
  have hSection : S.DefinableMap C (fun t => (t, x.val)) := S.definableMap_prodMk
    (S.definableMap_coordinateEmbedding (Embedding.refl (Fin m)) hC) (S.definable_const C x.val hC)
  have hMap : MapsTo (fun t => (t, x.val)) C (C ×ˢ T.model) := fun _ ht => ⟨ht, x.property⟩
  have hComposed := S.definable_comp hSection T.homeomorph.definable_forward hMap
  exact S.definable_comp hComposed f.definable_toFun (fun t ht => (T.homeomorph.maps_forward (hMap ht)).2)

private theorem nonempty_functionTrivialization_of_tracked_range (T : DefinableFamilyTrivialization S X Y C)
    (hD : S.Definable D) (hDC : D ⊆ C) {t₀ : Rn m} (ht₀ : t₀ ∈ D)
    (L : DefinableFamilyTrivialization S (FullLineFamily m) (T.functionTrack f) D) :
    Nonempty (DefinableFunctionTrivialization S f Y D) := by
  let e := L.fiberHomeomorph ht₀
  let g (x : Rn n) := f.toFun (T.homeomorph.forward (t₀, x))
  have hSection : S.DefinableMap T.model (fun x => (t₀, x)) := S.definableMap_prodMk
    (S.definable_const T.model t₀ T.definable_model)
    (S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) T.definable_model)
  have hMap : MapsTo (fun x => (t₀, x)) T.model (C ×ˢ T.model) := fun _ hx => ⟨hDC ht₀, hx⟩
  have hG : S.DefinableMap T.model g := S.definable_comp
    (S.definable_comp hSection T.homeomorph.definable_forward hMap) f.definable_toFun
    (fun _ hx => (T.homeomorph.maps_forward (hMap hx)).2)
  let idD := DefinableHomeomorph.refl (show DefinableSetOf S.Definable D from hD)
  let rangeHomeomorph := (idD.prod e.symm).trans L.homeomorph
  refine ⟨{
    domain := T.restrict f.definable_domain hD hDC
    modelFunction := g
    definable_modelFunction := hG
    rangeHomeomorph := rangeHomeomorph
    range_preserves_base := ?_
    commutes := ?_ }⟩
  · intro q hq
    exact L.preserves_base (q.1, e.inverse q.2) ⟨hq.1, e.maps_inverse (mem_univ _)⟩
  · intro q hq
    let x : T.model := ⟨q.2, hq.2⟩
    let z := e.inverse (g q.2)
    have hz : z ∈ L.model := e.maps_inverse (mem_univ _)
    have hRef := L.fiberHomeomorph_mem_part ht₀ x hz
    change (t₀, e.forward z) ∈ T.functionTrack f x ↔ z ∈ L.modelParts x at hRef
    rw [e.invOn.2 (mem_univ (g q.2))] at hRef
    have hPart : z ∈ L.modelParts x := hRef.mp ⟨hDC ht₀, rfl⟩
    have hqL : (q.1, z) ∈ D ×ˢ L.model := ⟨hq.1, hz⟩
    have hTrack := (L.compatible x (q.1, z) hqL).mpr hPart
    have hEq : (L.homeomorph.forward (q.1, z)).2 =
        f.toFun (T.homeomorph.forward ((L.homeomorph.forward (q.1, z)).1, q.2)) := hTrack.2
    rw [L.preserves_base (q.1, z) hqL] at hEq
    exact hEq.symm

/-- A domain trivialization with finite model can be refined near any type
in its base into a function trivialization. This also covers empty fibers. -/
theorem exists_functionTrivialization_near_type_of_finite_model
    (T : DefinableFamilyTrivialization S X Y C) (hFinite : T.model.Finite)
    (p : DefinableType S m) (hC : p.large C) :
    ∃ D, p.large D ∧ D ⊆ C ∧ Nonempty (DefinableFunctionTrivialization S f Y D) := by
  letI : Finite T.model := hFinite.to_subtype
  have hFull : DefinableSetOf S.Definable (FullLineFamily m) := S.definable_univ
  obtain ⟨B, hB, ⟨L⟩⟩ := S.exists_lineFiberTrivialization_near_type p hFull
    (T.definable_functionTrack (f := f) (p.large_definable hC))
  let D := C ∩ B
  have hD : p.large D := p.large_inter hC hB
  obtain ⟨t₀, ht₀⟩ := p.large_nonempty hD
  have hDdef := p.large_definable hD
  exact ⟨D, hD, inter_subset_left,
    T.nonempty_functionTrivialization_of_tracked_range hDdef inter_subset_left ht₀
      (L.restrict hFull hDdef inter_subset_right)⟩

end DefinableFamilyTrivialization

/-- A compatible domain Hardt partition for a family with finite domains
refines to a compatible function trivialization partition. -/
theorem IsDefinablePartition.exists_finiteDomainFunctionTrivialization {S : OMinStructure}
    {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)}
    {Y : ι → Set (Rn m × Rn n)} {P : Set (Set (Rn m))} (hP : IsDefinablePartition S univ P)
    (hTriv : ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C))
    (hFinite : ∀ t, (familyFiber X t).Finite) :
    ∃ Q : Set (Set (Rn m)), IsDefinablePartition S univ Q ∧
      ∀ D ∈ Q, (∃ C ∈ P, D ⊆ C) ∧ Nonempty (DefinableFunctionTrivialization S f Y D) := by
  refine S.exists_partition_of_type_local ?_ ?_
  · intro p
    obtain ⟨C, hC, hLarge⟩ := hP.exists_large_piece p p.large_univ
    obtain ⟨T⟩ := hTriv C hC
    obtain ⟨t, ht⟩ := p.large_nonempty hLarge
    let e := T.fiberHomeomorph ht
    have hModel : T.model.Finite := (hFinite t).of_injOn e.maps_forward e.bijOn.injOn
    obtain ⟨D, hD, hDC, hT⟩ := T.exists_functionTrivialization_near_type_of_finite_model (f := f) hModel p hLarge
    exact ⟨D, hD, ⟨C, hC, hDC⟩, hT⟩
  · rintro A B ⟨⟨C, hC, hAC⟩, ⟨T⟩⟩ hB hBA
    exact ⟨⟨C, hC, hBA.trans hAC⟩, ⟨T.restrict hB hBA⟩⟩

/-- Coste 5.24 for definable families whose real domains are all finite. -/
theorem OMinStructure.exists_finiteDomainFunctionTrivialization (S : OMinStructure)
    {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)}
    {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X)
    (hFinite : ∀ t, (familyFiber X t).Finite) :
    ∃ Q : Set (Set (Rn m)), IsDefinablePartition S univ Q ∧
      ∀ D ∈ Q, Nonempty (DefinableFunctionTrivialization S f Y D) := by
  obtain ⟨P, hP, hTriv⟩ := S.exists_hardt_partition f.definable_domain hY hSub
  obtain ⟨Q, hQ, hRefine⟩ := hP.exists_finiteDomainFunctionTrivialization hTriv hFinite
  exact ⟨Q, hQ, fun D hD => (hRefine D hD).2⟩

end LeanOMIN
