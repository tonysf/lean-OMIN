import LeanOMIN.Chapter5.FamilyMapContinuity

/-!
# Descent of homeomorphisms from generic fibers

Coste, Exercise 5.20. Descend both directions of a definable homeomorphism
and restrict the parameter set until the maps are continuous and inverse.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}

/-- Interchange the input and output blocks of a family of graph relations. -/
def swapFamilyGraph (Γ : Set (Rn m × Rn (n + k))) : Set (Rn m × Rn (k + n)) :=
  {p | (p.1, Fin.append (splitAtEquiv k n p.2).2 (splitAtEquiv k n p.2).1) ∈ Γ}

@[simp] theorem mem_swapFamilyGraph_append {Γ : Set (Rn m × Rn (n + k))}
    {t : Rn m} {u : Rn n} {v : Rn k} :
    (t, Fin.append v u) ∈ swapFamilyGraph Γ ↔ (t, Fin.append u v) ∈ Γ := by
  simp [swapFamilyGraph]

theorem definable_swapFamilyGraph {Γ : Set (Rn m × Rn (n + k))}
    (hΓ : DefinableSetOf S.Definable Γ) : DefinableSetOf S.Definable (swapFamilyGraph Γ) := by
  let P := (Rn m × Rn k) × Rn n
  have hFirst := S.definableMap_prod_fst (Rn m × Rn k) (Rn n)
  have ht := S.definable_comp hFirst (S.definableMap_prod_fst (Rn m) (Rn k)) (mapsTo_univ _ _)
  have hv := S.definable_comp hFirst (S.definableMap_prod_snd (Rn m) (Rn k)) (mapsTo_univ _ _)
  have hu := S.definableMap_prod_snd (Rn m × Rn k) (Rn n)
  let R : Set P := {p | ((p.1.1, p.2), p.1.2) ∈ graphRelation Γ}
  have hR : DefinableSetOf S.Definable R := by
    simpa only [R, mem_univ, true_and] using S.definable_preimageOn
      (S.definableMap_prodMk (S.definableMap_prodMk ht hu) hv) (definable_graphRelation hΓ)
  exact definable_familyRelation hR

theorem append_mem_genericFiber_swapFamilyGraph_iff {Γ : Set (Rn m × Rn (n + k))}
    (u : Fin n → DefinableGerm S l) (v : Fin k → DefinableGerm S l) :
    Fin.append v u ∈ genericFiber S l (swapFamilyGraph Γ) ↔ Fin.append u v ∈ genericFiber S l Γ := by
  obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
  obtain ⟨V, hV, rfl⟩ := exists_vectorRep v
  rw [append_vectorOfFun_mem_genericFiber_iff hV hU, append_vectorOfFun_mem_genericFiber_iff hU hV]
  exact eventually_congr (Eventually.of_forall fun _ => mem_swapFamilyGraph_append)

end DefinableGerm

namespace DefinableType

open DefinableGerm

variable {S : OMinStructure} {m n : ℕ}

/-- A restriction to a large part of the base has the same generic fiber. -/
theorem fiber_restrictFamily_eq (p : DefinableType S m) {A : Set (Rn m)} (hA : p.large A)
    (X : Set (Rn m × Rn n)) : p.fiber (restrictFamily X A) = p.fiber X := by
  have hNear : ∀ᶠ t in p.toFilter, t ∈ A :=
    (p.mem_toFilter_iff_of_definable (p.large_definable hA)).mpr hA
  ext u
  obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
  change vectorOfFun (l := p.toFilter) U hU ∈ genericFiber S p.toFilter (restrictFamily X A) ↔
    vectorOfFun (l := p.toFilter) U hU ∈ genericFiber S p.toFilter X
  rw [vectorOfFun_mem_genericFiber_iff, vectorOfFun_mem_genericFiber_iff]
  constructor
  · intro h
    exact h.mono (fun _ ht => ht.2)
  · intro h
    exact hNear.and h

end DefinableType

namespace DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}
    {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

/-- The identity family on a definable domain. -/
def identityMap (hX : DefinableSetOf S.Definable X) : DefinableFamilyMap S X X where
  toFun := Prod.snd
  definable_domain := hX
  definable_toFun := S.definable_restrict (subset_univ _) hX (S.definableMap_prod_snd (Rn m) (Rn n))
  mapsInto := fun _ h => h

@[simp] theorem genericMap_identityMap (hX : DefinableSetOf S.Definable X) :
    (identityMap hX).genericMap l = id := by
  funext x
  apply Subtype.ext
  apply ((identityMap hX).genericMap_eq_iff_mem_graph x x.val).mpr
  obtain ⟨u, hu, he⟩ := exists_vectorRep x.val
  rw [← he, append_vectorOfFun_mem_genericFiber_iff hu hu]
  have hMem : vectorOfFun (l := l) u hu ∈ genericFiber S l X := he.symm ▸ x.property
  exact ((vectorOfFun_mem_genericFiber_iff hu).mp hMem).mono fun _ ht =>
    (mem_graph_append_iff _).mpr ⟨ht, rfl⟩

/-- Restrict an already restricted family further along a subset of its base. -/
def onSmallerBase {A C : Set (Rn m)} (f : DefinableFamilyMap S (restrictFamily X A) (restrictFamily Y A))
    (hX : DefinableSetOf S.Definable X) (hC : S.Definable C) (hCA : C ⊆ A) :
    DefinableFamilyMap S (restrictFamily X C) (restrictFamily Y C) where
  toFun := f.toFun
  definable_domain := definable_restrictFamily hX hC
  definable_toFun := S.definable_restrict
    (show restrictFamily X C ⊆ restrictFamily X A from fun _ hp => ⟨hCA hp.1, hp.2⟩)
    (definable_restrictFamily hX hC) f.definable_toFun
  mapsInto := fun p hp => ⟨hp.1, (f.mapsInto p ⟨hCA hp.1, hp.2⟩).2⟩

theorem fiber_graph_onSmallerBase_eq (p : DefinableType S m) {A C : Set (Rn m)}
    (f : DefinableFamilyMap S (restrictFamily X A) (restrictFamily Y A))
    (hX : DefinableSetOf S.Definable X) (hC : p.large C) (hCA : C ⊆ A) :
    p.fiber (f.onSmallerBase hX (p.large_definable hC) hCA).graph = p.fiber f.graph := by
  let F := f.onSmallerBase hX (p.large_definable hC) hCA
  apply (genericFiber_eq_iff_eventually F.definable_graph f.definable_graph).mpr
  have hNear : ∀ᶠ t in p.toFilter, t ∈ C :=
    (p.mem_toFilter_iff_of_definable (p.large_definable hC)).mpr hC
  filter_upwards [hNear] with t ht z
  obtain ⟨⟨u, v⟩, rfl⟩ := (splitAtEquiv n k).symm.surjective z
  rw [splitAtEquiv_symm_apply, mem_graph_append_iff, mem_graph_append_iff]
  simp only [restrictFamily, mem_setOf_eq, ht, hCA ht, true_and, F, onSmallerBase]

end DefinableFamilyMap

namespace DefinableType

open DefinableGerm DefinableFamilyMap

variable {S : OMinStructure} {m n k : ℕ} {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

/-- A definable family describes the graph of a map on the generic fibers. -/
def IsGenericGraph (p : DefinableType S m) (Γ : Set (Rn m × Rn (n + k)))
    (F : p.fiber X → p.fiber Y) : Prop :=
  ∀ u v, Fin.append u v ∈ p.fiber Γ ↔ ∃ hu : u ∈ p.fiber X, (F ⟨u, hu⟩).val = v

private theorem IsGenericGraph.exists_familyMap {p : DefinableType S m} {Γ : Set (Rn m × Rn (n + k))}
    {F : p.fiber X → p.fiber Y} (h : p.IsGenericGraph Γ F)
    (hΓ : DefinableSetOf S.Definable Γ) (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y) :
    ∃ C, p.large C ∧ ∃ f : DefinableFamilyMap S (restrictFamily X C) (restrictFamily Y C),
      p.fiber f.graph = p.fiber Γ := by
  apply p.exists_familyMap_of_genericGraph hΓ hX hY
  · intro u
    constructor
    · intro hu
      exact ⟨(F ⟨u, hu⟩).val, (h _ _).mpr ⟨hu, rfl⟩⟩
    · rintro ⟨v, hV⟩
      exact ((h _ _).mp hV).choose
  · intro u v hUV
    obtain ⟨hu, hv⟩ := (h u v).mp hUV
    exact hv ▸ (F ⟨u, hu⟩).property
  · intro u v w hUV hUW
    obtain ⟨hu, hv⟩ := (h u v).mp hUV
    obtain ⟨_, hw⟩ := (h u w).mp hUW
    exact hv.symm.trans hw

private theorem IsGenericGraph.swapFamilyGraph {p : DefinableType S m}
    {Γ : Set (Rn m × Rn (n + k))} {H : p.fiber X ≃ₜ p.fiber Y} (h : p.IsGenericGraph Γ H) :
    p.IsGenericGraph (swapFamilyGraph Γ) H.symm := by
  intro v u
  rw [append_mem_genericFiber_swapFamilyGraph_iff (l := p.toFilter), h u v]
  constructor
  · rintro ⟨hu, hUV⟩
    have hv : v ∈ p.fiber Y := hUV ▸ (H ⟨u, hu⟩).property
    have he : H ⟨u, hu⟩ = ⟨v, hv⟩ := Subtype.ext hUV
    exact ⟨hv, by rw [← he, H.symm_apply_apply]⟩
  · rintro ⟨hv, hVU⟩
    have hu : u ∈ p.fiber X := hVU ▸ (H.symm ⟨v, hv⟩).property
    have he : H.symm ⟨v, hv⟩ = ⟨u, hu⟩ := Subtype.ext hVU
    exact ⟨hu, by rw [← he, H.apply_symm_apply]⟩

/-- A descended family evaluates to the represented generic map on the same input. -/
theorem IsGenericGraph.genericMap_eq {p : DefinableType S m} {Γ : Set (Rn m × Rn (n + k))}
    {F : p.fiber X → p.fiber Y} (h : p.IsGenericGraph Γ F) {D : Set (Rn m)} (hD : p.large D)
    (f : DefinableFamilyMap S (restrictFamily X D) (restrictFamily Y D)) (hf : p.fiber f.graph = p.fiber Γ)
    (x : p.fiber (restrictFamily X D)) : (f.genericMap p.toFilter x).val =
      (F ((Homeomorph.setCongr (p.fiber_restrictFamily_eq hD X)) x)).val := by
  apply (f.genericMap_eq_iff_mem_graph x _).mpr
  change Fin.append x.val _ ∈ p.fiber f.graph
  rw [hf]
  exact (h _ _).mpr ⟨(p.fiber_restrictFamily_eq hD X) ▸ x.property, rfl⟩

/-- Coste, Exercise 5.20. A definable homeomorphism of generic fibers descends
to a definable family of mutually inverse homeomorphisms on a large base. -/
theorem exists_familyHomeomorph_of_genericGraph [DefinableRealField S]
    (p : DefinableType S m) {Γ : Set (Rn m × Rn (n + k))}
    (hΓ : DefinableSetOf S.Definable Γ) (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y)
    (H : p.fiber X ≃ₜ p.fiber Y) (hGraph : p.IsGenericGraph Γ H) :
    ∃ C, p.large C ∧
      ∃ (f : DefinableFamilyMap S (restrictFamily X C) (restrictFamily Y C))
        (g : DefinableFamilyMap S (restrictFamily Y C) (restrictFamily X C)),
        p.fiber f.graph = p.fiber Γ ∧ p.fiber g.graph = p.fiber (swapFamilyGraph Γ) ∧
        ∃ e : restrictFamily X C ≃ₜ restrictFamily Y C,
          (∀ x, (e x).val = (x.val.1, f.toFun x.val)) ∧
          ∀ y, (e.symm y).val = (y.val.1, g.toFun y.val) := by
  obtain ⟨A, hA, f, hf⟩ := hGraph.exists_familyMap hΓ hX hY
  have hGraphInv := hGraph.swapFamilyGraph
  obtain ⟨B, hB, g, hg⟩ := hGraphInv.exists_familyMap (definable_swapFamilyGraph hΓ) hY hX
  let D := A ∩ B
  have hD : p.large D := p.large_inter hA hB
  let fD := f.onSmallerBase hX (p.large_definable hD) inter_subset_left
  let gD := g.onSmallerBase hY (p.large_definable hD) inter_subset_right
  have hfD : p.fiber fD.graph = p.fiber Γ :=
    (f.fiber_graph_onSmallerBase_eq p hX hD inter_subset_left).trans hf
  have hgD : p.fiber gD.graph = p.fiber (swapFamilyGraph Γ) :=
    (g.fiber_graph_onSmallerBase_eq p hY hD inter_subset_right).trans hg
  let eX := Homeomorph.setCongr (p.fiber_restrictFamily_eq hD X)
  let eY := Homeomorph.setCongr (p.fiber_restrictFamily_eq hD Y)
  let HD := eX.trans (H.trans eY.symm)
  have hfGen : fD.genericMap p.toFilter = HD := by
    funext x
    apply Subtype.ext
    exact hGraph.genericMap_eq hD fD hfD x
  have hgGen : gD.genericMap p.toFilter = HD.symm := by
    funext y
    apply Subtype.ext
    exact hGraphInv.genericMap_eq hD gD hgD y
  let idX := identityMap fD.definable_domain
  let idY := identityMap gD.definable_domain
  have hLeftGen : (gD.comp fD).genericMap p.toFilter = idX.genericMap p.toFilter := by
    rw [genericMap_comp, hfGen, hgGen, genericMap_identityMap]
    funext x
    exact HD.symm_apply_apply x
  have hRightGen : (fD.comp gD).genericMap p.toFilter = idY.genericMap p.toFilter := by
    rw [genericMap_comp, hfGen, hgGen, genericMap_identityMap]
    funext y
    exact HD.apply_symm_apply y
  have hLeft := (genericMap_eq_iff_eventually_eq (gD.comp fD) idX).mp hLeftGen
  have hRight := (genericMap_eq_iff_eventually_eq (fD.comp gD) idY).mp hRightGen
  obtain ⟨E, hE, hInverse⟩ := p.mem_toFilter_iff.mp (hLeft.and hRight)
  obtain ⟨U, hU, hFCont⟩ := (genericMap_continuous_iff_exists_large_restrictedMap p fD).mp (hfGen ▸ HD.continuous)
  obtain ⟨V, hV, hGCont⟩ := (genericMap_continuous_iff_exists_large_restrictedMap p gD).mp (hgGen ▸ HD.symm.continuous)
  let C := D ∩ (U ∩ (V ∩ E))
  have hC : p.large C := p.large_inter hD (p.large_inter hU (p.large_inter hV hE))
  let F := fD.onSmallerBase hX (p.large_definable hC) inter_subset_left
  let G := gD.onSmallerBase hY (p.large_definable hC) inter_subset_left
  have hFC : ContinuousOn F.toFun (restrictFamily X C) :=
    ((fD.continuous_restrictedMap_iff U).mp hFCont).mono (fun _ hz => ⟨hz.1.2.1, hz.1.1, hz.2⟩)
  have hGC : ContinuousOn G.toFun (restrictFamily Y C) :=
    ((gD.continuous_restrictedMap_iff V).mp hGCont).mono (fun _ hz => ⟨hz.1.2.2.1, hz.1.1, hz.2⟩)
  let e : restrictFamily X C ≃ₜ restrictFamily Y C := {
    toFun := fun x => ⟨(x.val.1, F.toFun x.val), F.mapsInto x.val x.property⟩
    invFun := fun y => ⟨(y.val.1, G.toFun y.val), G.mapsInto y.val y.property⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl
      ((hInverse x.property.1.2.2.2).1 x.val.2 ⟨x.property.1.1, x.property.2⟩))
    right_inv := fun y => Subtype.ext (Prod.ext rfl
      ((hInverse y.property.1.2.2.2).2 y.val.2 ⟨y.property.1.1, y.property.2⟩))
    continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_restrict.mp hFC)).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_restrict.mp hGC)).subtype_mk _ }
  refine ⟨C, hC, F, G, ?_, ?_, e, fun _ => rfl, fun _ => rfl⟩
  · exact (fD.fiber_graph_onSmallerBase_eq p hX hC inter_subset_left).trans hfD
  · exact (gD.fiber_graph_onSmallerBase_eq p hY hC inter_subset_left).trans hgD

end DefinableType

end LeanOMIN
