import LeanOMIN.Chapter5.HardtReduction

open Set Function

namespace LeanOMIN

/-- Pull a family back along a change to its parameter coordinates. -/
def pullbackFamilyBase {d m n : ℕ} (f : Rn d → Rn m) (X : Set (Rn m × Rn n)) : Set (Rn d × Rn n) :=
  Prod.map f id ⁻¹' X

theorem OMinStructure.definable_pullbackFamilyBase (S : OMinStructure) {d m n : ℕ} {f : Rn d → Rn m}
    (hf : S.DefinableMap univ f) {X : Set (Rn m × Rn n)} (hX : DefinableSetOf S.Definable X) :
    DefinableSetOf S.Definable (pullbackFamilyBase f X) := by
  have h₁ := S.definable_comp (S.definableMap_prod_fst (Rn d) (Rn n)) hf (mapsTo_univ _ _)
  have he : S.DefinableMap (univ : Set (Rn d × Rn n)) (Prod.map f id) :=
    S.definableMap_prodMk h₁ (S.definableMap_prod_snd (Rn d) (Rn n))
  simpa only [pullbackFamilyBase, mem_univ, true_and] using S.definable_preimageOn he hX

/-- A chart from an entire real coordinate space transports its finite
partition to the chart image. -/
theorem IsDefinablePartition.image_baseChart {S : OMinStructure} {d m : ℕ}
    {B : Set (Rn m)} {P : Set (Set (Rn d))} (hP : IsDefinablePartition S univ P)
    (e : DefinableHomeomorph S (univ : Set (Rn d)) B) :
    IsDefinablePartition S B ((fun C => e.forward '' C) '' P) := by
  have heInj : Injective e.forward := fun x y he => e.bijOn.injOn (mem_univ x) (mem_univ y) he
  refine ⟨hP.finite.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hn
    exact disjoint_image_of_injective heInj
      (hP.disjoint hC hD (fun he => hn (congrArg (fun U => e.forward '' U) he)))
  · ext y
    constructor
    · rintro ⟨_, ⟨C, _, rfl⟩, ⟨x, _, rfl⟩⟩
      exact e.maps_forward (mem_univ x)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := e.bijOn.surjOn hy
      rw [← hP.cover] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      exact ⟨e.forward '' C, mem_image_of_mem _ hC, mem_image_of_mem _ hxC⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact S.definable_image (S.definable_restrict (subset_univ C) (hP.definable C hC) e.definable_forward)
  · rintro _ ⟨C, hC, rfl⟩
    exact (hP.nonempty C hC).image _

/-- A compatible trivialization in chart coordinates descends to the
corresponding part of the original base. -/
def DefinableFamilyTrivialization.transportBaseChart {S : OMinStructure} {d m n : ℕ} {ι : Type*}
    {B : Set (Rn m)} (e : DefinableHomeomorph S (univ : Set (Rn d)) B)
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn d)}
    (hX : DefinableSetOf S.Definable X) (hC : S.Definable C)
    (T : DefinableFamilyTrivialization S (pullbackFamilyBase e.forward X)
      (fun i => pullbackFamilyBase e.forward (Y i)) C) :
    DefinableFamilyTrivialization S X Y (e.forward '' C) := by
  let C' := e.forward '' C
  have hC' : S.Definable C' :=
    S.definable_image (S.definable_restrict (subset_univ C) hC e.definable_forward)
  let eC : DefinableHomeomorph S C C' := e.restrict (subset_univ C)
    (by rintro _ ⟨x, _, rfl⟩; exact e.maps_forward (mem_univ x)) hC hC' (fun x hx => by
      constructor
      · rintro ⟨u, hu, he⟩
        exact (e.bijOn.injOn (mem_univ u) hx he) ▸ hu
      · exact mem_image_of_mem _)
  let E := eC.prod (DefinableHomeomorph.refl (show DefinableSetOf S.Definable (univ : Set (Rn n)) from
    S.definable_univ))
  let H : DefinableHomeomorph S (restrictFamily (pullbackFamilyBase e.forward X) C) (restrictFamily X C') :=
    E.restrict (fun _ q => ⟨q.1, mem_univ _⟩) (fun _ q => ⟨q.1, mem_univ _⟩)
      T.homeomorph.definable_target (definable_restrictFamily hX hC') (fun p hp => by
        change (eC.forward p.1 ∈ C' ∧ Prod.map e.forward id p ∈ X) ↔
          p.1 ∈ C ∧ Prod.map e.forward id p ∈ X
        exact ⟨fun h => ⟨hp.1, h.2⟩, fun h => ⟨eC.maps_forward h.1, h.2⟩⟩)
  let L := eC.symm.prod (DefinableHomeomorph.refl (show DefinableSetOf S.Definable T.model from T.definable_model))
  let F := (L.trans T.homeomorph).trans H
  refine ⟨T.model, T.definable_model, T.modelParts, T.definable_modelParts, T.modelParts_subset, F, ?_, ?_⟩
  · intro q hq
    change e.forward (T.homeomorph.forward (L.forward q)).1 = q.1
    rw [T.preserves_base _ (L.maps_forward hq)]
    exact eC.invOn.2 hq.1
  · intro i q hq
    exact T.compatible i _ (L.maps_forward hq)

/-- Every definable family is trivially a product over a singleton base. -/
def DefinableFamilyTrivialization.singleton (S : OMinStructure) {m n : ℕ} {ι : Type*}
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)} (a : Rn m)
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) :
    DefinableFamilyTrivialization S X Y {a} := by
  let slice (x : Rn n) := (a, x)
  let F := slice ⁻¹' X
  let G (i : ι) := (slice ⁻¹' Y i) ∩ F
  have hId : S.DefinableMap (univ : Set (Rn n)) (id : Rn n → Rn n) :=
    S.definableMap_coordinateEmbedding (Embedding.refl _) S.definable_univ
  have hSlice : S.DefinableMap (univ : Set (Rn n)) slice :=
    S.definableMap_prodMk (S.definable_const _ a S.definable_univ) hId
  have hPreimage (A : Set (Rn m × Rn n)) (hA : DefinableSetOf S.Definable A) : S.Definable (slice ⁻¹' A) := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn hSlice hA
  have hF := hPreimage X hX
  have hG (i : ι) : S.Definable (G i) := S.definable_inter (hPreimage _ (hY i)) hF
  let D := ({a} : Set (Rn m)) ×ˢ F
  have hD : DefinableSetOf S.Definable D := S.definable_prod (S.definable_singleton a) hF
  have hEq : D = restrictFamily X ({a} : Set (Rn m)) := by
    ext ⟨x, z⟩
    change (x ∈ {a} ∧ slice z ∈ X) ↔ x ∈ {a} ∧ (x, z) ∈ X
    refine and_congr_right (fun h => ?_)
    rw [mem_singleton_iff.mp h]
  let e : DefinableHomeomorph S D (restrictFamily X ({a} : Set (Rn m))) :=
    (DefinableHomeomorph.refl hD).restrict subset_rfl hEq.symm.subset hD
      (definable_restrictFamily hX (S.definable_singleton a))
      (fun _ hp => ⟨fun _ => hp, fun _ => hEq ▸ hp⟩)
  refine ⟨F, hF, G, hG, fun _ => inter_subset_right, e, fun _ _ => rfl, ?_⟩
  rintro i ⟨x, z⟩ ⟨hx, hz⟩
  have he : x = a := mem_singleton_iff.mp hx
  subst x
  exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩

end LeanOMIN
