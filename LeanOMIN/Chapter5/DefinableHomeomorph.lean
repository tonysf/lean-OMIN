import LeanOMIN.Ominimal.ProductMaps
import LeanOMIN.Ominimal.MapOperations

open Set Function

namespace LeanOMIN

/-- A homeomorphism of definable subsets, represented by continuous definable
maps on their respective domains. -/
structure DefinableHomeomorph (S : OMinStructure) {X Y : Type}
    [RnEncoding X] [RnEncoding Y] [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) where
  forward : X → Y
  inverse : Y → X
  maps_forward : MapsTo forward A B
  maps_inverse : MapsTo inverse B A
  invOn : InvOn inverse forward A B
  definable_forward : S.DefinableMap A forward
  definable_inverse : S.DefinableMap B inverse
  continuous_forward : ContinuousOn forward A
  continuous_inverse : ContinuousOn inverse B

namespace DefinableHomeomorph

variable {S : OMinStructure} {X Y Z : Type} [RnEncoding X] [RnEncoding Y] [RnEncoding Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}

protected theorem bijOn (e : DefinableHomeomorph S A B) : BijOn e.forward A B :=
  e.invOn.bijOn e.maps_forward e.maps_inverse

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem definable_domain {D : Set X} {f : X → Y} (hf : S.DefinableMap D f) :
    DefinableSetOf S.Definable D := by
  have h := S.definable_existsLast (P := fun x y => x ∈ D ∧ y = f x) hf
  simpa only [exists_eq_right, setOf_mem_eq] using h

protected theorem definable_source (e : DefinableHomeomorph S A B) : DefinableSetOf S.Definable A :=
  definable_domain e.definable_forward

protected theorem definable_target (e : DefinableHomeomorph S A B) : DefinableSetOf S.Definable B :=
  definable_domain e.definable_inverse

/-- A bijection and its set-theoretic inverse give the definable homeomorphism. -/
noncomputable def of_invFunOn [Nonempty X] {f : X → Y} (hf : BijOn f A B)
    (hfD : S.DefinableMap A f) (hgD : S.DefinableMap B (invFunOn f A))
    (hfC : ContinuousOn f A) (hgC : ContinuousOn (invFunOn f A) B) : DefinableHomeomorph S A B where
  forward := f
  inverse := invFunOn f A
  maps_forward := hf.mapsTo
  maps_inverse := hf.surjOn.mapsTo_invFunOn
  invOn := hf.invOn_invFunOn
  definable_forward := hfD
  definable_inverse := hgD
  continuous_forward := hfC
  continuous_inverse := hgC

protected def symm (e : DefinableHomeomorph S A B) : DefinableHomeomorph S B A where
  forward := e.inverse
  inverse := e.forward
  maps_forward := e.maps_inverse
  maps_inverse := e.maps_forward
  invOn := e.invOn.symm
  definable_forward := e.definable_inverse
  definable_inverse := e.definable_forward
  continuous_forward := e.continuous_inverse
  continuous_inverse := e.continuous_forward

protected def trans (e : DefinableHomeomorph S A B) (f : DefinableHomeomorph S B C) :
    DefinableHomeomorph S A C where
  forward := f.forward ∘ e.forward
  inverse := e.inverse ∘ f.inverse
  maps_forward := f.maps_forward.comp e.maps_forward
  maps_inverse := e.maps_inverse.comp f.maps_inverse
  invOn := ⟨fun x hx => by
    change e.inverse (f.inverse (f.forward (e.forward x))) = x
    rw [f.invOn.1 (e.maps_forward hx), e.invOn.1 hx], fun z hz => by
    change f.forward (e.forward (e.inverse (f.inverse z))) = z
    rw [e.invOn.2 (f.maps_inverse hz), f.invOn.2 hz]⟩
  definable_forward := S.definable_comp e.definable_forward f.definable_forward e.maps_forward
  definable_inverse := S.definable_comp f.definable_inverse e.definable_inverse f.maps_inverse
  continuous_forward := f.continuous_forward.comp e.continuous_forward e.maps_forward
  continuous_inverse := e.continuous_inverse.comp f.continuous_inverse f.maps_inverse

protected def refl (hA : DefinableSetOf S.Definable A) : DefinableHomeomorph S A A := by
  have hId : S.DefinableMap A (id : X → X) := by
    rw [S.definableMap_iff_encoded]
    have he : RnEncoding.equiv ∘ (id : X → X) ∘ (RnEncoding.equiv (α := X)).symm = id :=
      funext (RnEncoding.equiv (α := X)).apply_symm_apply
    rw [he]
    exact S.definableMap_coordinateEmbedding (Embedding.refl _) hA
  exact ⟨id, id, mapsTo_id _, mapsTo_id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    hId, hId, continuous_id.continuousOn, continuous_id.continuousOn⟩

/-- A chosen coordinate encoding and its inverse are definable. If both are
continuous, they give a definable homeomorphism of their ambient spaces. -/
def ofEncoding (S : OMinStructure) (X : Type) [RnEncoding X] [TopologicalSpace X]
    (hCont : Continuous (RnEncoding.equiv (α := X)))
    (hInvCont : Continuous (RnEncoding.equiv (α := X)).symm) :
    DefinableHomeomorph S (univ : Set X) (univ : Set (Rn (RnEncoding.dim X))) := by
  let e := RnEncoding.equiv (α := X)
  have hId : S.DefinableMap (univ : Set (Rn (RnEncoding.dim X))) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl _) S.definable_univ
  have he : (e ∘ e.symm) = id := funext e.apply_symm_apply
  have hf : S.DefinableMap (univ : Set X) e := by
    rw [S.definableMap_iff_encoded]
    change S.DefinableMap (e.symm ⁻¹' univ) (e ∘ e.symm)
    rwa [preimage_univ, he]
  have hg : S.DefinableMap (univ : Set (Rn (RnEncoding.dim X))) e.symm := by
    rw [S.definableMap_iff_encoded]
    change S.DefinableMap (univ : Set (Rn (RnEncoding.dim X))) (e ∘ e.symm)
    rwa [he]
  exact ⟨e, e.symm, mapsTo_univ _ _, mapsTo_univ _ _,
    ⟨fun x _ => e.symm_apply_apply x, fun y _ => e.apply_symm_apply y⟩,
    hf, hg, hCont.continuousOn, hInvCont.continuousOn⟩

/-- Restrict to a pair of definable subsets matched by the homeomorphism. -/
def restrict (e : DefinableHomeomorph S A B) {A' : Set X} {B' : Set Y}
    (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAD : DefinableSetOf S.Definable A') (hBD : DefinableSetOf S.Definable B')
    (hMatch : ∀ x ∈ A, e.forward x ∈ B' ↔ x ∈ A') : DefinableHomeomorph S A' B' where
  forward := e.forward
  inverse := e.inverse
  maps_forward := fun _ hx => (hMatch _ (hA hx)).mpr hx
  maps_inverse := fun y hy => (hMatch _ (e.maps_inverse (hB hy))).mp (by rwa [e.invOn.2 (hB hy)])
  invOn := ⟨fun _ hx => e.invOn.1 (hA hx), fun _ hy => e.invOn.2 (hB hy)⟩
  definable_forward := S.definable_restrict hA hAD e.definable_forward
  definable_inverse := S.definable_restrict hB hBD e.definable_inverse
  continuous_forward := e.continuous_forward.mono hA
  continuous_inverse := e.continuous_inverse.mono hB

protected def toHomeomorph (e : DefinableHomeomorph S A B) : A ≃ₜ B where
  toFun := e.maps_forward.restrict e.forward A B
  invFun := e.maps_inverse.restrict e.inverse B A
  left_inv := fun x => Subtype.ext (e.invOn.1 x.property)
  right_inv := fun y => Subtype.ext (e.invOn.2 y.property)
  continuous_toFun := e.continuous_forward.mapsToRestrict e.maps_forward
  continuous_invFun := e.continuous_inverse.mapsToRestrict e.maps_inverse

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem definableMap_prodMap {U V : Type} [RnEncoding U] [RnEncoding V]
    {D : Set U} {f : X → Y} {g : U → V} (hf : S.DefinableMap A f) (hg : S.DefinableMap D g) :
    S.DefinableMap (A ×ˢ D) (Prod.map f g) := by
  have hAD : DefinableSetOf S.Definable (A ×ˢ D) :=
    S.definable_prod (definable_domain hf) (definable_domain hg)
  have h₁ := S.definable_restrict (subset_univ (A ×ˢ D)) hAD (S.definableMap_prod_fst X U)
  have h₂ := S.definable_restrict (subset_univ (A ×ˢ D)) hAD (S.definableMap_prod_snd X U)
  exact S.definableMap_prodMk (S.definable_comp h₁ hf (fun _ hp => hp.1))
    (S.definable_comp h₂ hg (fun _ hp => hp.2))

protected def prod {U V : Type} [RnEncoding U] [RnEncoding V] [TopologicalSpace U] [TopologicalSpace V]
    {D : Set U} {E : Set V} (e : DefinableHomeomorph S A B) (f : DefinableHomeomorph S D E) :
    DefinableHomeomorph S (A ×ˢ D) (B ×ˢ E) where
  forward := Prod.map e.forward f.forward
  inverse := Prod.map e.inverse f.inverse
  maps_forward := fun _ hp => ⟨e.maps_forward hp.1, f.maps_forward hp.2⟩
  maps_inverse := fun _ hp => ⟨e.maps_inverse hp.1, f.maps_inverse hp.2⟩
  invOn := ⟨fun _ hp => Prod.ext (e.invOn.1 hp.1) (f.invOn.1 hp.2),
    fun _ hp => Prod.ext (e.invOn.2 hp.1) (f.invOn.2 hp.2)⟩
  definable_forward := definableMap_prodMap e.definable_forward f.definable_forward
  definable_inverse := definableMap_prodMap e.definable_inverse f.definable_inverse
  continuous_forward := (e.continuous_forward.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
    (f.continuous_forward.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  continuous_inverse := (e.continuous_inverse.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
    (f.continuous_inverse.comp continuous_snd.continuousOn (fun _ hp => hp.2))

end DefinableHomeomorph

end LeanOMIN
