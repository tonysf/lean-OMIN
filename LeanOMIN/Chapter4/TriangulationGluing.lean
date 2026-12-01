import LeanOMIN.Ominimal.Coordinates

open Set Function

namespace LeanOMIN

/-- Continuity on finitely many closed pieces implies continuity on their union. -/
theorem continuousOn_iUnion_of_finite_closed {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] {D : ι → Set X} {g : X → Y}
    (hClosed : ∀ i, IsClosed (D i)) (hg : ∀ i, ContinuousOn g (D i)) :
    ContinuousOn g (⋃ i, D i) := by
  apply continuousOn_iff_isClosed.mpr
  intro F hF
  refine ⟨⋃ i, D i ∩ g ⁻¹' F, isClosed_iUnion_of_finite
    (fun i => (hg i).preimage_isClosed_of_isClosed (hClosed i) hF), ?_⟩
  ext x
  constructor
  · rintro ⟨hxF, hxD⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
    exact ⟨mem_iUnion.mpr ⟨i, hi, hxF⟩, hxD⟩
  · rintro ⟨hx, hxD⟩
    obtain ⟨i, _, hxF⟩ := mem_iUnion.mp hx
    exact ⟨hxF, hxD⟩

private theorem definableMap_congrOn {S : OMinStructure} {α β : Type}
    [RnEncoding α] [RnEncoding β] {A : Set α} {f g : α → β}
    (hf : S.DefinableMap A f) (h : EqOn g f A) : S.DefinableMap A g := by
  change S.Definable (encodeSet (α × β) (rawGraph A g))
  have he : rawGraph A g = rawGraph A f := by
    ext p
    change (p.1 ∈ A ∧ p.2 = g p.1) ↔ (p.1 ∈ A ∧ p.2 = f p.1)
    exact and_congr_right (fun hp => by rw [h hp])
  rw [he]
  exact hf

private theorem definableMap_iUnion_finite {S : OMinStructure} {α β : Type}
    [RnEncoding α] [RnEncoding β] {ι : Type*} [Finite ι]
    {D : ι → Set α} {g : α → β} (hg : ∀ i, S.DefinableMap (D i) g) :
    S.DefinableMap (⋃ i, D i) g := by
  have hc (i : ι) : S.Definable {z | z ∉ encodeSet (α × β) (rawGraph (D i) g)} :=
    S.definable_compl (hg i)
  change S.Definable (encodeSet (α × β) _)
  convert S.definable_compl (S.definable_setOf_forall hc) using 1
  ext z
  let p := (RnEncoding.equiv (α := α × β)).symm z
  change (p.1 ∈ ⋃ i, D i) ∧ p.2 = g p.1 ↔ ¬ ∀ i, ¬ (p.1 ∈ D i ∧ p.2 = g p.1)
  simp only [mem_iUnion, not_forall, not_not]
  exact ⟨fun ⟨⟨i, hi⟩, he⟩ => ⟨i, hi, he⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩

/-- Compatible continuous definable maps on finitely many closed pieces glue
to a continuous definable map on their union. -/
theorem OMinStructure.exists_definableMap_glue_finite_closed (S : OMinStructure)
    {α β : Type} [RnEncoding α] [RnEncoding β] [TopologicalSpace α] [TopologicalSpace β] [Inhabited β]
    {ι : Type*} [Finite ι] {D : ι → Set α} {f : ι → α → β}
    (hClosed : ∀ i, IsClosed (D i)) (hDef : ∀ i, S.DefinableMap (D i) (f i))
    (hCont : ∀ i, ContinuousOn (f i) (D i))
    (hAgree : ∀ i j, EqOn (f i) (f j) (D i ∩ D j)) :
    ∃ g : α → β, S.DefinableMap (⋃ i, D i) g ∧ ContinuousOn g (⋃ i, D i) ∧
      ∀ i, EqOn g (f i) (D i) := by
  classical
  let g (x : α) : β := if hx : ∃ i, x ∈ D i then f (Classical.choose hx) x else default
  have hOn (i : ι) : EqOn g (f i) (D i) := by
    intro x hx
    have hex : ∃ j, x ∈ D j := ⟨i, hx⟩
    simp only [g, dif_pos hex]
    exact hAgree _ _ ⟨Classical.choose_spec hex, hx⟩
  exact ⟨g, definableMap_iUnion_finite (fun i => definableMap_congrOn (hDef i) (hOn i)),
    continuousOn_iUnion_of_finite_closed hClosed (fun i => (hCont i).congr (hOn i)), hOn⟩

/-- Compatible bijections glue to a bijection if their domain intersections
map onto the corresponding target intersections. -/
theorem bijOn_iUnion_of_eqOn {X Y ι : Type*} {D : ι → Set X} {E : ι → Set Y}
    {f : ι → X → Y} {g : X → Y} (hAgree : ∀ i, EqOn g (f i) (D i))
    (hBij : ∀ i, BijOn (f i) (D i) (E i))
    (hMeet : ∀ i j, f i '' (D i ∩ D j) = E i ∩ E j) :
    BijOn g (⋃ i, D i) (⋃ i, E i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (hAgree i hi).symm ▸ (hBij i).mapsTo hi⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hMem : g x ∈ E i ∩ E j :=
      ⟨(hAgree i hi).symm ▸ (hBij i).mapsTo hi,
        he.symm ▸ (hAgree j hj).symm ▸ (hBij j).mapsTo hj⟩
    rw [← hMeet i j] at hMem
    obtain ⟨z, ⟨hzi, hzj⟩, hz⟩ := hMem
    have hz' : g z = g x := (hAgree i hzi).trans hz
    exact ((hBij i).injOn hi hzi ((hAgree i hi).symm.trans (hz.symm))).trans
      ((hBij j).injOn hzj hj ((hAgree j hzj).symm.trans (hz'.trans (he.trans (hAgree j hj)))))
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, he⟩ := (hBij i).surjOn hi
    exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, (hAgree i hx).trans he⟩

end LeanOMIN
