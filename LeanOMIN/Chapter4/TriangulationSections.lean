import LeanOMIN.Chapter2.BaseFiberTransport
import LeanOMIN.Chapter4.FiniteFiberFrontier
import LeanOMIN.Chapter4.SimplexGeometry
import LeanOMIN.Chapter4.TriangulationBase

open Set Function Geometry

namespace LeanOMIN

/-- Pulling a compact fiber family back to a compact base by a continuous map
preserves compactness. -/
theorem isCompact_baseFiberPreimage {m n : ℕ} {D : Set (Rn n)} {φ : Rn n → Rn m}
    {F : Set (Rn (m + 1))} (hD : IsCompact D) (hF : IsCompact F) (hφ : ContinuousOn φ D) :
    IsCompact (baseFiberPreimage D φ F) := by
  let e := Fin.appendHomeomorph (X := ℝ) n 1
  let f := Fin.appendHomeomorph (X := ℝ) m 1
  let H := {p : Rn n × Rn 1 | p.1 ∈ D ∧ f (φ p.1, p.2) ∈ F}
  let T := (fun z => (f.symm z).2) '' F
  have hT : IsCompact T := hF.image f.symm.continuous.snd
  have hCont : ContinuousOn (fun p : Rn n × Rn 1 => f (φ p.1, p.2)) (D ×ˢ univ) :=
    f.continuous.comp_continuousOn
      ((hφ.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
        continuous_snd.continuousOn)
  have hClosed : IsClosed H := by
    have h := hCont.preimage_isClosed_of_isClosed (hD.isClosed.prod isClosed_univ) hF.isClosed
    convert h using 1
    ext p
    simp only [H, mem_setOf_eq, mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true]
  have hSub : H ⊆ D ×ˢ T := by
    rintro ⟨x, y⟩ ⟨hx, hxy⟩
    exact ⟨hx, ⟨f (φ x, y), hxy, congrArg Prod.snd (f.symm_apply_apply (φ x, y))⟩⟩
  have hH : IsCompact H := (hD.prod hT).of_isClosed_subset hClosed hSub
  have hImage : e '' H = baseFiberPreimage D φ F := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    rw [e.injective.mem_set_image]
    change (x ∈ D ∧ Fin.append (φ x) y ∈ F) ↔ Fin.append x y ∈ baseFiberPreimage D φ F
    exact fin_append_mem_baseFiberPreimage.symm
  rw [← hImage]
  exact hH.image e.continuous

theorem finite_coordinateFiber_baseFiberPreimage {m n : ℕ} {D : Set (Rn n)}
    {φ : Rn n → Rn m} {F : Set (Rn (m + 1))}
    (hF : ∀ x, (coordinateFiber x F).Finite) (x : Rn n) :
    (coordinateFiber x (baseFiberPreimage D φ F)).Finite :=
  (hF (φ x)).subset fun _ hy => (fin_append_mem_baseFiberPreimage.mp hy).2

namespace DefinableTriangulation

variable {S : OMinStructure} {m : ℕ} {A : Set (Rn m)} {sets : List (Set (Rn m))}
  {vertexCondition : Rn m → Prop} (T : DefinableTriangulation S A sets vertexCondition)

theorem space_definable : S.Definable T.complex.space := by
  rw [← prefixProjection_graphCell T.complex.space T.map]
  exact S.definable_projection (S.definableGraphCell T.map_definable)

theorem image_of_intrinsicInterior_subset_of_mem {B : Set (Rn m)} (hB : B ∈ sets)
    {s : Finset (Rn m)} (hs : s ∈ T.complex.faces)
    {x : Rn m} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m))))
    (hxb : T.map x ∈ B) :
    MapsTo T.map (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m)))) B := by
  obtain ⟨U, hU, hEq⟩ := T.adapted B hB
  rw [hEq] at hxb
  obtain ⟨t, htU, y, hy, hxy⟩ := mem_iUnion₂.mp hxb
  have hyK := T.complex.convexHull_subset_space (hU htU) (intrinsicInterior_subset hy)
  have hxK := T.complex.convexHull_subset_space hs (intrinsicInterior_subset hx)
  have he := T.map_bijective.injOn hyK hxK hxy
  rw [he] at hy
  obtain ⟨u, _, hu⟩ := existsUnique_face_of_mem_space T.complex T.finite_faces hxK
  have hts : t = s := (hu t ⟨hU htU, hy⟩).trans (hu s ⟨hs, hx⟩).symm
  have hsU : s ∈ U := hts ▸ htU
  intro z hz
  rw [hEq]
  exact mem_iUnion₂.mpr ⟨s, hsU, z, hz, rfl⟩

end DefinableTriangulation

/-- Ordered frontier sections over the interior of a simplex, extended to its
closed convex hull. They can coincide along proper faces. -/
structure ExtendedFrontierSections (S : OMinStructure) {m : ℕ}
    (F : Set (Rn (m + 1))) (s : Finset (Rn m)) (k : ℕ) where
  cut : Fin k → Rn m → ℝ
  cut_definable : ∀ i, S.DefinableMap (convexHull ℝ (s : Set (Rn m))) (cut i)
  cut_continuous : ∀ i, ContinuousOn (cut i) (convexHull ℝ (s : Set (Rn m)))
  cut_strictMono : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m))),
    StrictMono (fun i => cut i x)
  graph_in_frontier : ∀ i x, x ∈ convexHull ℝ (s : Set (Rn m)) →
    Fin.append x (scalarToRn1 (cut i x)) ∈ F
  frontier_mem : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m))), ∀ t,
    Fin.append x (scalarToRn1 t) ∈ F ↔ ∃ i, t = cut i x

namespace ExtendedFrontierSections

variable {S : OMinStructure} {m k : ℕ} {F : Set (Rn (m + 1))} {s : Finset (Rn m)}
  (E : ExtendedFrontierSections S F s k)

theorem cut_monotone_on_closed (hs : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → Rn m)) {x : Rn m} (hx : x ∈ convexHull ℝ (s : Set (Rn m))) :
    Monotone (fun i => E.cut i x) := by
  intro i j hij
  let O := intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m)))
  have he : closure O = convexHull ℝ (s : Set (Rn m)) := closure_intrinsicInterior_simplex hs hi
  rw [← he] at hx
  exact le_on_closure (fun _ hy => (E.cut_strictMono _ hy).monotone hij)
    (he.symm ▸ E.cut_continuous i) (he.symm ▸ E.cut_continuous j) hx

/-- A section over a simplex agrees with one section over each nonempty face. -/
theorem exists_eqOn_child {j : ℕ} {t : Finset (Rn m)} (hSub : t ⊆ s) (ht : t.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : t → Rn m)) (E' : ExtendedFrontierSections S F t j)
    (i : Fin k) : ∃ r : Fin j, EqOn (E.cut i) (E'.cut r) (convexHull ℝ (t : Set (Rn m))) := by
  let O := intrinsicInterior ℝ (convexHull ℝ (t : Set (Rn m)))
  have hO : Convex ℝ O := convex_intrinsicInterior_simplex ht hi
  have hNe : O.Nonempty := (intrinsicInterior_nonempty (convex_convexHull ℝ _)).mpr
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr ht))
  have hSubHull : convexHull ℝ (t : Set (Rn m)) ⊆ convexHull ℝ (s : Set (Rn m)) :=
    convexHull_mono hSub
  have hCont : ContinuousOn (E.cut i) (convexHull ℝ (t : Set (Rn m))) :=
    (E.cut_continuous i).mono hSubHull
  have hMem (x : Rn m) (hx : x ∈ O) : ∃ r, E.cut i x = E'.cut r x :=
    (E'.frontier_mem x hx _).mp (E.graph_in_frontier i x (hSubHull (intrinsicInterior_subset hx)))
  obtain ⟨r, hr⟩ := eqOn_one_of_mem_orderedGraphs (hO.isConnected hNe)
    (fun r => (E'.cut_continuous r).mono intrinsicInterior_subset) (hCont.mono intrinsicInterior_subset)
    E'.cut_strictMono hMem
  exact ⟨r, hr.of_subset_closure hCont (E'.cut_continuous r) intrinsicInterior_subset
    (closure_intrinsicInterior_simplex ht hi).symm.subset⟩

end ExtendedFrontierSections

/-- Pull back the ordered sections by the base triangulation and extend them
over each closed simplex. The open simplex stays in a single stack. -/
theorem FrontierStackDecomposition.exists_extendedFrontierSections {S : OMinStructure} {m : ℕ}
    {F : Set (Rn (m + 1))} {sets : List (Set (Rn (m + 1)))}
    {vertexCondition : Rn m → Prop}
    (D : FrontierStackDecomposition S F sets)
    (T : DefinableTriangulation S (prefixProjection m 1 F) D.supportedBaseCarriers vertexCondition)
    (hFCompact : IsCompact F) (hFinite : ∀ x, (coordinateFiber x F).Finite)
    {s : Finset (Rn m)} (hs : s ∈ T.complex.faces) :
    ∃ (b : {b // b ∈ D.base.cells}), 0 < D.size b ∧
      MapsTo T.map (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m)))) b.val.carrier ∧
      ∃ E : ExtendedFrontierSections S (baseFiberPreimage T.complex.space T.map F) s (D.size b),
        ∀ i, EqOn (E.cut i) (D.cut b i ∘ T.map)
          (intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m)))) := by
  let O := intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn m)))
  let F' := baseFiberPreimage T.complex.space T.map F
  have hsNe := T.complex.nonempty_of_mem_faces hs
  have hsInd := T.complex.indep hs
  have hOC : Convex ℝ O := convex_intrinsicInterior_simplex hsNe hsInd
  have hOdef : S.Definable O := S.definableIntrinsicInterior_simplex hsNe hsInd
  have hOclose : closure O = convexHull ℝ (s : Set (Rn m)) :=
    closure_intrinsicInterior_simplex hsNe hsInd
  have hOSpace : O ⊆ T.complex.space :=
    intrinsicInterior_subset.trans (T.complex.convexHull_subset_space hs)
  have hONe : O.Nonempty := (intrinsicInterior_nonempty (convex_convexHull ℝ _)).mpr
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hsNe))
  obtain ⟨x, hx⟩ := hONe
  obtain ⟨U, hU, hxU⟩ := D.exists_supportedBaseCarrier (T.map_bijective.mapsTo (hOSpace hx))
  have hMap : MapsTo T.map O U := T.image_of_intrinsicInterior_subset_of_mem hU hs hx hxU
  obtain ⟨b, hb, rfl⟩ := D.mem_supportedBaseCarriers.mp hU
  have hF' : IsCompact F' := isCompact_baseFiberPreimage T.isCompact_space hFCompact T.map_continuous
  have hOldGraph (i : Fin (D.size b)) (y : Rn m) (hy : y ∈ O) :
      Fin.append y (scalarToRn1 (D.cut b i (T.map y))) ∈ F' :=
    fin_append_mem_baseFiberPreimage.mpr ⟨hOSpace hy,
      (D.frontier_mem b (T.map y) (hMap hy) _).mpr ⟨i, rfl⟩⟩
  have hExt (i : Fin (D.size b)) :
      ∃ f : Rn m → ℝ, S.DefinableMap (convexHull ℝ (s : Set (Rn m))) f ∧
        ContinuousOn f (convexHull ℝ (s : Set (Rn m))) ∧ EqOn f (D.cut b i ∘ T.map) O ∧
        ∀ y, y ∈ convexHull ℝ (s : Set (Rn m)) → Fin.append y (scalarToRn1 (f y)) ∈ F' := by
    let g := D.cut b i ∘ T.map
    have hg : S.DefinableMap O g :=
      S.definable_comp (S.definable_restrict hOSpace hOdef T.map_definable) (D.cut_definable b i) hMap
    have hCont : ContinuousOn g O :=
      (D.cut_continuous b i).comp (T.map_continuous.mono hOSpace) hMap
    obtain ⟨f, hf, hfCont, hEq, hGraphEq⟩ :=
      S.exists_continuous_definable_extension_of_finiteFibers_of_convex hOdef hOC
      hF'.isClosed hF'.isBounded (finite_coordinateFiber_baseFiberPreimage hFinite) hg hCont (hOldGraph i)
    refine ⟨f, hOclose ▸ hf, hOclose ▸ hfCont, hEq, ?_⟩
    have hSub : encodeSet (Rn m × ℝ) (rawGraph O g) ⊆ F' := by
      intro z hz
      rw [← fin_append_scalar_split z] at hz ⊢
      simp only [mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1,
        rawGraph, mem_setOf_eq] at hz
      obtain ⟨hy, hr⟩ := hz
      rw [hr]
      exact hOldGraph i _ hy
    intro y hy
    have hy' : y ∈ closure O := hOclose.symm ▸ hy
    have hNew : Fin.append y (scalarToRn1 (f y)) ∈
        encodeSet (Rn m × ℝ) (rawGraph (closure O) f) := by
      simpa only [mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1,
        rawGraph, mem_setOf_eq, and_true] using hy'
    rw [hGraphEq] at hNew
    exact closure_minimal hSub hF'.isClosed hNew
  choose f hf hfCont hfEq hfGraph using hExt
  refine ⟨b, hb, hMap, ⟨f, hf, hfCont, ?_, hfGraph, ?_⟩, hfEq⟩
  · intro y hy i j hij
    change f i y < f j y
    rw [hfEq i hy, hfEq j hy]
    exact D.cut_strictMono b (T.map y) (hMap hy) hij
  · intro y hy t
    rw [fin_append_mem_baseFiberPreimage, and_iff_right (hOSpace hy), D.frontier_mem b _ (hMap hy)]
    exact exists_congr fun i => by rw [hfEq i hy]; rfl

end LeanOMIN
