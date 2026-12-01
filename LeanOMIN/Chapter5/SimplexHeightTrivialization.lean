import LeanOMIN.Chapter5.SimplexHeightRelation
import LeanOMIN.Chapter5.DefinableHomeomorph

open Set Function Geometry Filter

namespace LeanOMIN

private theorem continuousOn_pointAtHeight {X : Type*} [TopologicalSpace X] {n : ℕ}
    {D : Set X} {L : Rn n →ₗ[ℝ] ℝ} (hL : Continuous L) {x y : X → Rn n} {t : X → ℝ}
    (hx : ContinuousOn x D) (hy : ContinuousOn y D) (ht : ContinuousOn t D)
    (hxy : ∀ p ∈ D, L (x p) < L (y p)) :
    ContinuousOn (fun p => pointAtHeight L (t p) (x p) (y p)) D := by
  have hLx := hL.comp_continuousOn hx
  have hLy := hL.comp_continuousOn hy
  have hDen : ∀ p ∈ D, (L ∘ y - L ∘ x) p ≠ 0 :=
    fun p hp => (sub_pos.mpr (hxy p hp)).ne'
  exact hx.add (((ht.sub hLx).div (hLy.sub hLx) hDen).smul (hy.sub hx))

private theorem definableMap_pointAtHeight (S : OMinStructure) {X : Type} [RnEncoding X] {n : ℕ}
    {D : Set X} {L : Rn n →ₗ[ℝ] ℝ} (hL : S.DefinableMap (univ : Set (Rn n)) L)
    (hD : DefinableSetOf S.Definable D) {x y : X → Rn n} {t : X → ℝ}
    (hx : S.DefinableMap D x) (hy : S.DefinableMap D y) (ht : S.DefinableMap D t)
    (hxy : ∀ p ∈ D, L (x p) < L (y p)) :
    S.DefinableMap D (fun p => pointAtHeight L (t p) (x p) (y p)) := by
  have hLx := S.definable_comp hx hL (mapsTo_univ _ _)
  have hLy := S.definable_comp hy hL (mapsTo_univ _ _)
  have hDen : ∀ p ∈ D, (L ∘ y - L ∘ x) p ≠ 0 := fun p hp => (sub_pos.mpr (hxy p hp)).ne'
  have hFrac := OMinStructure.definableMap_div (OMinStructure.definableMap_sub ht hLx)
    (OMinStructure.definableMap_sub hLy hLx) hDen
  apply S.definableMap_of_coordinateRn hD
  intro i
  have hXi := S.definableMap_coordinate hx i
  have hYi := S.definableMap_coordinate hy i
  exact OMinStructure.definableMap_add hXi
    (OMinStructure.definableMap_mul hFrac (OMinStructure.definableMap_sub hYi hXi))

variable {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {L : Rn n →ₗ[ℝ] ℝ}
  {a b c : ℝ} {J : Set ℝ}

private theorem simplexHeightRelation_compact (hFinite : K.faces.Finite) (hL : Continuous L)
    (hab : a < b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) (hJ : IsCompact J) :
    IsCompact (simplexHeightRelation K L a c J) := by
  letI : Finite (SimplexFace K) := hFinite
  unfold simplexHeightRelation
  apply isCompact_iUnion
  intro s
  let P := (s.lowHull L a ×ˢ s.highHull L a) ×ˢ J
  have hP : IsCompact P :=
    (((s.lowVertices L a).finite_toSet.isCompact_convexHull ℝ).prod
      ((s.highVertices L a).finite_toSet.isCompact_convexHull ℝ)).prod hJ
  have hPos : ∀ p : (Rn n × Rn n) × ℝ, p ∈ P → L p.1.1 < L p.1.2 := fun _ hp =>
    (s.lowHull_height_le L hp.1.1).trans_lt (hab.trans_le (s.highHull_le_height L hGap hp.1.2))
  exact hP.image_of_continuousOn
    (((continuousOn_pointAtHeight hL continuous_fst.fst.continuousOn
      continuous_fst.snd.continuousOn continuousOn_const hPos).prodMk continuous_snd.continuousOn).prodMk
      (continuousOn_pointAtHeight hL continuous_fst.fst.continuousOn
        continuous_fst.snd.continuousOn continuous_snd.continuousOn hPos))

private theorem definable_simplexHeightRelation (S : OMinStructure) (hFinite : K.faces.Finite)
    (hL : S.DefinableMap (univ : Set (Rn n)) L) (hab : a < b)
    (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) (hJ : DefinableSetOf S.Definable J) :
    DefinableSetOf S.Definable (simplexHeightRelation K L a c J) := by
  letI : Finite (SimplexFace K) := hFinite
  unfold simplexHeightRelation
  change S.Definable (encodeSet _ _)
  rw [encodeSet, preimage_iUnion]
  apply S.definable_iUnion_finite
  intro s
  let P := (s.lowHull L a ×ˢ s.highHull L a) ×ˢ J
  have hP : DefinableSetOf S.Definable P :=
    S.definable_prod (S.definable_prod (S.definableConvexHull_finset (s.lowVertices L a))
      (S.definableConvexHull_finset (s.highVertices L a))) hJ
  have hP₁ : S.DefinableMap P Prod.fst :=
    S.definable_restrict (subset_univ P) hP (S.definableMap_prod_fst (Rn n × Rn n) ℝ)
  have ht : S.DefinableMap P Prod.snd :=
    S.definable_restrict (subset_univ P) hP (S.definableMap_prod_snd (Rn n × Rn n) ℝ)
  have hx : S.DefinableMap P (fun p => p.1.1) :=
    S.definable_comp hP₁ (S.definableMap_prod_fst (Rn n) (Rn n)) (mapsTo_univ _ _)
  have hy : S.DefinableMap P (fun p => p.1.2) :=
    S.definable_comp hP₁ (S.definableMap_prod_snd (Rn n) (Rn n)) (mapsTo_univ _ _)
  have hPos : ∀ p : (Rn n × Rn n) × ℝ, p ∈ P → L p.1.1 < L p.1.2 := fun _ hp =>
    (s.lowHull_height_le L hp.1.1).trans_lt (hab.trans_le (s.highHull_le_height L hGap hp.1.2))
  exact S.definable_image (S.definableMap_prodMk (S.definableMap_prodMk
    (definableMap_pointAtHeight S hL hP hx hy (S.definable_const P c hP) hPos) ht)
    (definableMap_pointAtHeight S hL hP hx hy ht hPos))

private theorem simplexHeightRelation_restrict (hJ : J ⊆ Ioo a b) :
    simplexHeightRelation K L a c J =
      {p ∈ simplexHeightRelation K L a c (Ioo a b) | p.1.2 ∈ J} := by
  ext ⟨⟨w, t⟩, z⟩
  rw [mem_setOf_eq, mem_simplexHeightRelation_iff, mem_simplexHeightRelation_iff]
  exact ⟨fun h => ⟨⟨hJ h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private theorem exists_rawGraph_of_bijective_fst {X Y : Type*} [Nonempty X] [Nonempty Y]
    {A : Set X} {R : Set (X × Y)} (hF : BijOn Prod.fst R A) :
    ∃ f : X → Y, rawGraph A f = R := by
  let q := invFunOn Prod.fst R
  let f := Prod.snd ∘ q
  have hMem (x : X) (hx : x ∈ A) : (x, f x) ∈ R := by
    have hq : q x ∈ R := hF.surjOn.mapsTo_invFunOn hx
    have hEq : q x = (x, f x) := Prod.ext (hF.surjOn.rightInvOn_invFunOn hx) rfl
    exact hEq ▸ hq
  refine ⟨f, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    change y = f x at hy
    rw [hy]
    exact hMem x hx
  · intro h
    have hx : x ∈ A := hF.mapsTo h
    have he : (x, y) = (x, f x) := hF.injOn h (hMem x hx) rfl
    have hy := congrArg (fun p : X × Y => p.2) he
    exact ⟨hx, hy⟩

private theorem mem_image_swap {X Y : Type*} {R : Set (X × Y)} {p : Y × X} :
    p ∈ Prod.swap '' R ↔ p.swap ∈ R := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [Prod.swap_swap] using hq
  · intro hp
    exact ⟨p.swap, hp, Prod.swap_swap p⟩

private theorem continuousOn_of_locally_compact_graph {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [Inhabited Y]
    {A : Set X} {f : X → Y}
    (h : ∀ x ∈ A, ∃ U : Set X, x ∈ U ∧ U ∈ nhdsWithin x A ∧ IsCompact (rawGraph U f)) :
    ContinuousOn f A := by
  intro x hx
  obtain ⟨U, hxU, hU, hGraph⟩ := h x hx
  have hBij : BijOn Prod.fst (rawGraph U f) U := by
    refine ⟨fun _ hP => hP.1, ?_, ?_⟩
    · rintro ⟨p, y⟩ ⟨_, hy⟩ ⟨p', y'⟩ ⟨_, hy'⟩ he
      change p = p' at he
      change y = f p at hy
      change y' = f p' at hy'
      subst p'
      rw [hy, hy']
    · intro p hp
      exact ⟨(p, f p), ⟨hp, rfl⟩, rfl⟩
  obtain ⟨g, hg, he⟩ := exists_continuousOn_of_compact_bijective_fst hGraph hBij
  have hfg : EqOn f g U := by
    intro p hp
    exact (show (p, f p) ∈ rawGraph U g from he.symm ▸ ⟨hp, rfl⟩).2
  exact ((hg.congr hfg) x hxU).mono_of_mem_nhdsWithin hU

private theorem interval_nhdsWithin {X : Type*} [TopologicalSpace X] {A : Set X} {f : X → ℝ}
    (hf : Continuous f) {x : X} {d e : ℝ} (hx : f x ∈ Ioo d e) :
    {p ∈ A | f p ∈ Icc d e} ∈ nhdsWithin x A := by
  have hopen : f ⁻¹' Ioo d e ∈ nhds x := (isOpen_Ioo.preimage hf).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with p hp hNear
  exact ⟨hp, Ioo_subset_Icc_self hNear⟩

private theorem exists_definable_simplexHeightTrivialization_graph (S : OMinStructure)
    (K : SimplicialComplex ℝ (Rn n)) (hFinite : K.faces.Finite) (L : Rn n →ₗ[ℝ] ℝ)
    (hLdef : S.DefinableMap (univ : Set (Rn n)) L) (hLcont : Continuous L)
    (hc : c ∈ Ioo a b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) :
    let F := simplexHeightSlice K L c
    let U := simplexHeightBand K L (Ioo a b)
    ∃ (f : Rn n × ℝ → Rn n) (g : Rn n → Rn n × ℝ),
      rawGraph (F ×ˢ Ioo a b) f = simplexHeightRelation K L a c (Ioo a b) ∧
      S.DefinableMap (F ×ˢ Ioo a b) f ∧ S.DefinableMap U g ∧
      ContinuousOn f (F ×ˢ Ioo a b) ∧ ContinuousOn g U ∧
      BijOn f (F ×ˢ Ioo a b) U ∧ InvOn g f (F ×ˢ Ioo a b) U ∧
      (∀ p ∈ F ×ˢ Ioo a b, L (f p) = p.2) ∧
      ∀ (s : SimplexFace K), ∀ p ∈ F ×ˢ Ioo a b, f p ∈ s.interior ↔ p.1 ∈ s.interior := by
  let F := simplexHeightSlice K L c
  let D := F ×ˢ Ioo a b
  let U := simplexHeightBand K L (Ioo a b)
  let R := simplexHeightRelation K L a c (Ioo a b)
  have hab := hc.1.trans hc.2
  have hRD : DefinableSetOf S.Definable R :=
    definable_simplexHeightRelation S hFinite hLdef hab hGap (S.definableIoo a b)
  obtain ⟨hFst, hSnd⟩ := simplexHeightRelation_bijective_projections hc hGap (J := Ioo a b) subset_rfl
  obtain ⟨f, hfGraph⟩ := exists_rawGraph_of_bijective_fst hFst
  have hfGraphR : rawGraph D f = R := hfGraph
  have hBij : BijOn f D U := bijOn_of_bijective_snd_rawGraph (hfGraph.symm ▸ hSnd)
  let g := invFunOn f D
  have hInv : InvOn g f D U := hBij.invOn_invFunOn
  have hPair (p : Rn n × ℝ) (hp : p ∈ D) : (p, f p) ∈ R := by
    change (p, f p) ∈ simplexHeightRelation K L a c (Ioo a b)
    rw [← hfGraph]
    exact ⟨hp, rfl⟩
  have hHeight (p : Rn n × ℝ) (hp : p ∈ D) : L (f p) = p.2 :=
    simplexHeightRelation_height_eq hc hGap subset_rfl (hPair p hp)
  have hgGraph : rawGraph U g = Prod.swap '' R := by
    ext ⟨z, p⟩
    rw [mem_image_swap, ← hfGraphR]
    change (z ∈ U ∧ p = g z) ↔ p ∈ D ∧ z = f p
    constructor
    · rintro ⟨hz, rfl⟩
      exact ⟨hBij.surjOn.mapsTo_invFunOn hz, (hInv.2 hz).symm⟩
    · rintro ⟨hp, rfl⟩
      exact ⟨hBij.mapsTo hp, (hInv.1 hp).symm⟩
  have hfDef : S.DefinableMap D f := by
    change DefinableSetOf S.Definable (rawGraph D f)
    rw [hfGraphR]
    exact hRD
  have hgDef : S.DefinableMap U g := by
    change DefinableSetOf S.Definable (rawGraph U g)
    rw [hgGraph]
    have h₁ := S.definable_restrict (subset_univ R) hRD (S.definableMap_prod_fst (Rn n × ℝ) (Rn n))
    have h₂ := S.definable_restrict (subset_univ R) hRD (S.definableMap_prod_snd (Rn n × ℝ) (Rn n))
    exact S.definable_image (S.definableMap_prodMk h₂ h₁)
  have hfClip (J : Set ℝ) (hJ : J ⊆ Ioo a b) :
      rawGraph (F ×ˢ J) f = simplexHeightRelation K L a c J := by
    rw [simplexHeightRelation_restrict hJ, ← hfGraph]
    ext ⟨p, z⟩
    change ((p.1 ∈ F ∧ p.2 ∈ J) ∧ z = f p) ↔ ((p.1 ∈ F ∧ p.2 ∈ Ioo a b) ∧ z = f p) ∧ p.2 ∈ J
    exact ⟨fun hp => ⟨⟨⟨hp.1.1, hJ hp.1.2⟩, hp.2⟩, hp.1.2⟩,
      fun hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩⟩
  have hgClip (J : Set ℝ) (hJ : J ⊆ Ioo a b) :
      rawGraph (simplexHeightBand K L J) g = Prod.swap '' simplexHeightRelation K L a c J := by
    ext ⟨z, p⟩
    rw [mem_image_swap, simplexHeightRelation_restrict hJ, mem_setOf_eq]
    change (z, p) ∈ rawGraph (simplexHeightBand K L J) g ↔ (z, p).swap ∈ R ∧ p.2 ∈ J
    rw [← mem_image_swap, ← hgGraph]
    change ((z ∈ K.space ∧ L z ∈ J) ∧ p = g z) ↔ (z ∈ U ∧ p = g z) ∧ p.2 ∈ J
    have hZ (hz : z ∈ U) (he : p = g z) : L z = p.2 := by
      rw [he, ← hHeight (g z) (hBij.surjOn.mapsTo_invFunOn hz), hInv.2 hz]
    constructor
    · rintro ⟨⟨hz, hJz⟩, he⟩
      have hzU : z ∈ U := ⟨hz, hJ hJz⟩
      exact ⟨⟨hzU, he⟩, hZ hzU he ▸ hJz⟩
    · rintro ⟨⟨hz, he⟩, hJp⟩
      exact ⟨⟨hz.1, (hZ hz he).symm ▸ hJp⟩, he⟩
  have hfC : ContinuousOn f D := by
    apply continuousOn_of_locally_compact_graph
    intro p hp
    obtain ⟨d, had, hdp⟩ := exists_between hp.2.1
    obtain ⟨e, hpe, heb⟩ := exists_between hp.2.2
    have hJ : Icc d e ⊆ Ioo a b := fun _ h => ⟨had.trans_le h.1, h.2.trans_lt heb⟩
    refine ⟨F ×ˢ Icc d e, ⟨hp.1, hdp.le, hpe.le⟩, ?_, ?_⟩
    · exact Filter.mem_of_superset (interval_nhdsWithin (A := D) continuous_snd ⟨hdp, hpe⟩)
        (fun _ h => ⟨h.1.1, h.2⟩)
    · rw [hfClip _ hJ]
      exact simplexHeightRelation_compact hFinite hLcont hab hGap isCompact_Icc
  have hgC : ContinuousOn g U := by
    apply continuousOn_of_locally_compact_graph
    intro z hz
    obtain ⟨d, had, hdz⟩ := exists_between hz.2.1
    obtain ⟨e, hze, heb⟩ := exists_between hz.2.2
    have hJ : Icc d e ⊆ Ioo a b := fun _ h => ⟨had.trans_le h.1, h.2.trans_lt heb⟩
    refine ⟨simplexHeightBand K L (Icc d e), ⟨hz.1, hdz.le, hze.le⟩, ?_, ?_⟩
    · exact Filter.mem_of_superset (interval_nhdsWithin (A := U) hLcont ⟨hdz, hze⟩)
        (fun _ h => ⟨h.1.1, h.2⟩)
    · rw [hgClip _ hJ]
      exact (simplexHeightRelation_compact hFinite hLcont hab hGap isCompact_Icc).image continuous_swap
  refine ⟨f, g, hfGraphR, hfDef, hgDef, hfC, hgC, hBij, hInv, hHeight, ?_⟩
  intro s p hp
  exact simplexHeightRelation_interior_iff hc hGap hFinite subset_rfl (hPair p hp) s

/-- The levels of a finite simplicial complex between consecutive vertex
heights are definably trivial, with every relatively open face preserved. -/
theorem OMinStructure.exists_definable_simplexHeightTrivialization (S : OMinStructure)
    (K : SimplicialComplex ℝ (Rn n)) (hFinite : K.faces.Finite) (L : Rn n →ₗ[ℝ] ℝ)
    (hLdef : S.DefinableMap (univ : Set (Rn n)) L) (hLcont : Continuous L)
    (hc : c ∈ Ioo a b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) :
    let F := simplexHeightSlice K L c
    let U := simplexHeightBand K L (Ioo a b)
    ∃ (f : Rn n × ℝ → Rn n) (g : Rn n → Rn n × ℝ),
      S.DefinableMap (F ×ˢ Ioo a b) f ∧ S.DefinableMap U g ∧
      ContinuousOn f (F ×ˢ Ioo a b) ∧ ContinuousOn g U ∧
      BijOn f (F ×ˢ Ioo a b) U ∧ InvOn g f (F ×ˢ Ioo a b) U ∧
      (∀ p ∈ F ×ˢ Ioo a b, L (f p) = p.2) ∧
      ∀ (s : SimplexFace K), ∀ p ∈ F ×ˢ Ioo a b, f p ∈ s.interior ↔ p.1 ∈ s.interior := by
  obtain ⟨f, g, _, h⟩ := exists_definable_simplexHeightTrivialization_graph S K hFinite L hLdef hLcont hc hGap
  exact ⟨f, g, h⟩

/-- The height matching extends continuously to the lower end of the gap.
It fixes the reference slice and is a definable homeomorphism above the lower end. -/
theorem OMinStructure.exists_definable_simplexHeightExtension (S : OMinStructure)
    (K : SimplicialComplex ℝ (Rn n)) (hFinite : K.faces.Finite) (L : Rn n →ₗ[ℝ] ℝ)
    (hLdef : S.DefinableMap (univ : Set (Rn n)) L) (hLcont : Continuous L)
    (hc : c ∈ Ioo a b) (hGap : ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v) :
    let F := simplexHeightSlice K L c
    ∃ h : Rn n × ℝ → Rn n, S.DefinableMap (F ×ˢ Icc a c) h ∧ ContinuousOn h (F ×ˢ Icc a c) ∧
      MapsTo h (F ×ˢ Icc a c) (simplexHeightBand K L (Icc a c)) ∧
      (∀ p ∈ F ×ˢ Icc a c, L (h p) = p.2) ∧ (∀ x ∈ F, h (x, c) = x) ∧
      ∃ e : DefinableHomeomorph S (F ×ˢ Ioc a c) (simplexHeightBand K L (Ioc a c)),
        EqOn h e.forward (F ×ˢ Ioc a c) := by
  let F := simplexHeightSlice K L c
  let R := simplexHeightRelation K L a c (Icc a c)
  have hab := hc.1.trans hc.2
  have hClosed : Icc a c ⊆ Icc a b := fun _ h => ⟨h.1, h.2.trans hc.2.le⟩
  have hOpen : Ioc a c ⊆ Ioo a b := fun _ h => ⟨h.1, h.2.trans_lt hc.2⟩
  have hFst : BijOn Prod.fst R (F ×ˢ Icc a c) := simplexHeightRelation_bijOn_fst hc hGap hClosed
  have hR := simplexHeightRelation_compact (c := c) hFinite hLcont hab hGap
    (isCompact_Icc : IsCompact (Icc a c))
  obtain ⟨h, hhCont, hhGraph⟩ := exists_continuousOn_of_compact_bijective_fst hR hFst
  have hhDef : S.DefinableMap (F ×ˢ Icc a c) h := by
    change DefinableSetOf S.Definable (rawGraph (F ×ˢ Icc a c) h)
    rw [hhGraph]
    exact definable_simplexHeightRelation S hFinite hLdef hab hGap (S.definableIcc a c)
  have hPair (p : Rn n × ℝ) (hp : p ∈ F ×ˢ Icc a c) : (p, h p) ∈ R := by
    change (p, h p) ∈ simplexHeightRelation K L a c (Icc a c)
    rw [← hhGraph]
    exact ⟨hp, rfl⟩
  have hData (p : Rn n × ℝ) (hp : p ∈ F ×ˢ Icc a c) :=
    (simplexHeightRelation_data hc hGap hClosed (hPair p hp)).2
  obtain ⟨f, g, hfGraph, hfDef, hgDef, hfCont, hgCont, hBij, hInv, hHeight, _⟩ :=
    exists_definable_simplexHeightTrivialization_graph S K hFinite L hLdef hLcont hc hGap
  have hgMaps : MapsTo g (simplexHeightBand K L (Ioo a b)) (F ×ˢ Ioo a b) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hBij.surjOn hz
    rw [hInv.1 hp]
    exact hp
  let e : DefinableHomeomorph S (F ×ˢ Ioo a b) (simplexHeightBand K L (Ioo a b)) :=
    ⟨f, g, hBij.mapsTo, hgMaps, hInv, hfDef, hgDef, hfCont, hgCont⟩
  letI : Finite (SimplexFace K) := hFinite
  have hK : S.Definable K.space := by
    have hUnion : K.space = ⋃ s : SimplexFace K, s.hull := by
      ext z
      rw [SimplicialComplex.mem_space_iff, mem_iUnion]
      exact ⟨fun ⟨s, hs, hz⟩ => ⟨⟨s, hs⟩, hz⟩, fun ⟨s, hz⟩ => ⟨s.val, s.property, hz⟩⟩
    rw [hUnion]
    exact S.definable_iUnion_finite fun s => s.definable_hull S
  have hLdef' : S.DefinableMap K.space L := S.definable_restrict (subset_univ K.space) hK hLdef
  have hFdef : S.Definable F := S.definable_eq_of_definableMaps hLdef' (S.definable_const K.space c hK)
  have hJ : DefinableSetOf S.Definable (Ioc a c) := by
    have ha : DefinableSetOf S.Definable ({a} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc a a
    rw [← Icc_diff_left, diff_eq]
    exact S.definable_inter (S.definableIcc a c) (S.definable_compl ha)
  let e' : DefinableHomeomorph S (F ×ˢ Ioc a c) (simplexHeightBand K L (Ioc a c)) :=
    e.restrict (fun _ hp => ⟨hp.1, hOpen hp.2⟩) (fun _ hz => ⟨hz.1, hOpen hz.2⟩)
      (S.definable_prod hFdef hJ) (S.definable_preimageOn hLdef' hJ) (fun p hp => by
        change (f p ∈ K.space ∧ L (f p) ∈ Ioc a c) ↔ p.1 ∈ F ∧ p.2 ∈ Ioc a c
        rw [hHeight p hp]
        exact ⟨fun hz => ⟨hp.1, hz.2⟩, fun hq => ⟨(hBij.mapsTo hp).1, hq.2⟩⟩)
  refine ⟨h, hhDef, hhCont, fun p hp => (hData p hp).1, fun p hp => (hData p hp).2, ?_, e', ?_⟩
  · intro x hx
    have hRef : (c : ℝ) ∈ Icc a c := ⟨hc.1.le, le_rfl⟩
    obtain ⟨_, _, _, _, _, _, hEq, hEq'⟩ := mem_simplexHeightRelation_iff.mp (hPair (x, c) ⟨hx, hRef⟩)
    exact hEq'.symm.trans hEq
  · rintro ⟨x, t⟩ hp
    have hInt : (x, t) ∈ F ×ˢ Ioo a b := ⟨hp.1, hOpen hp.2⟩
    have hGraph : ((x, t), f (x, t)) ∈ simplexHeightRelation K L a c (Ioo a b) := by
      rw [← hfGraph]
      exact ⟨hInt, rfl⟩
    obtain ⟨_, s, u, hu, v, hv, he, he'⟩ := mem_simplexHeightRelation_iff.mp hGraph
    have hClosedT : t ∈ Icc a c := ⟨hp.2.1.le, hp.2.2⟩
    have hGraph' : ((x, t), f (x, t)) ∈ R :=
      mem_simplexHeightRelation_iff.mpr ⟨hClosedT, s, u, hu, v, hv, he, he'⟩
    have hEq : ((x, t), h (x, t)) = ((x, t), f (x, t)) := hFst.injOn (hPair (x, t) ⟨hp.1, hClosedT⟩) hGraph' rfl
    exact congrArg Prod.snd hEq

end LeanOMIN
