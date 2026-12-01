import LeanOMIN.Chapter4.PrismCellFamily
import LeanOMIN.Chapter4.TriangulationTransport

open Set Function Geometry

namespace LeanOMIN

private theorem isCompact_realFiber {n : ℕ} {A : Set (Rn (n + 1))}
    (hA : IsCompact A) (x : Rn n) : IsCompact (realFiber A x) := by
  let e := appendRealLinearEquiv n
  let t (z : Rn (n + 1)) := (e.symm z).2
  have ht : Continuous t := e.symm.continuous.snd
  have hClosed : IsClosed (realFiber A x) := by
    have hEq : realFiber A x = (fun r : ℝ => e (x, r)) ⁻¹' A := by
      ext r
      change Fin.append x (scalarToRn1 r) ∈ A ↔ appendRealLinearEquiv n (x, r) ∈ A
      rw [appendRealLinearEquiv_apply]
    rw [hEq]
    exact hA.isClosed.preimage (e.continuous.comp (continuous_const.prodMk continuous_id))
  apply (hA.image ht).of_isClosed_subset hClosed
  intro r hr
  have hr' : e (x, r) ∈ A := by simpa only [e, appendRealLinearEquiv_apply] using hr
  exact ⟨e (x, r), hr', congrArg Prod.snd (e.symm_apply_apply _)⟩

/-- The extrema of a nonempty compact real fiber lie in its fiber frontier. -/
theorem realFiber_fiberFrontier_bounds {n : ℕ} {A : Set (Rn (n + 1))}
    (hA : IsCompact A) {x : Rn n} {t : ℝ} (ht : t ∈ realFiber A x) :
    ∃ l u : ℝ, Fin.append x (scalarToRn1 l) ∈ fiberFrontier A ∧
      Fin.append x (scalarToRn1 u) ∈ fiberFrontier A ∧ t ∈ Icc l u := by
  let B := realFiber A x
  have hC : IsCompact B := isCompact_realFiber hA x
  obtain ⟨l, hl, hMin⟩ := hC.exists_isLeast ⟨t, ht⟩
  obtain ⟨u, hu, hMax⟩ := hC.exists_isGreatest ⟨t, ht⟩
  refine ⟨l, u, ?_, ?_, hMin ht, hMax ht⟩
  · apply fin_append_mem_fiberFrontier.mpr
    change l ∈ frontier B
    rw [frontier, hC.isClosed.closure_eq]
    refine ⟨hl, fun h => ?_⟩
    obtain ⟨a, b, ⟨ha, hb⟩, hI⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds h)
    obtain ⟨r, hr, hrl⟩ := exists_between ha
    exact hrl.not_ge (hMin (interior_subset (hI ⟨hr, hrl.trans hb⟩)))
  · apply fin_append_mem_fiberFrontier.mpr
    change u ∈ frontier B
    rw [frontier, hC.isClosed.closure_eq]
    refine ⟨hu, fun h => ?_⟩
    obtain ⟨a, b, ⟨ha, hb⟩, hI⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds h)
    obtain ⟨r, hur, hr⟩ := exists_between hb
    exact hur.not_ge (hMax (interior_subset (hI ⟨ha.trans hur, hr⟩)))

theorem prefixProjection_fiberFrontier_eq_of_isCompact {n : ℕ} {A : Set (Rn (n + 1))}
    (hA : IsCompact A) : prefixProjection n 1 (fiberFrontier A) = prefixProjection n 1 A := by
  apply subset_antisymm ?_ ?_
  · rintro x ⟨t, ht⟩
    exact ⟨t, hA.isClosed.closure_eq ▸ frontier_subset_closure (fiberFrontier_subset_frontier A ht)⟩
  · rintro x ⟨t, ht⟩
    have ht' : rn1ToScalar t ∈ realFiber A x := by
      change Fin.append x (scalarToRn1 (rn1ToScalar t)) ∈ A
      rwa [scalarToRn1_rn1ToScalar]
    obtain ⟨l, _, hl, _, _⟩ := realFiber_fiberFrontier_bounds hA ht'
    exact ⟨scalarToRn1 l, hl⟩

private structure PulledBackStacks {S : OMinStructure} {n : ℕ} {F : Set (Rn (n + 1))}
    {sets : List (Set (Rn (n + 1)))} {baseVertices : Rn n → Prop}
    (D : FrontierStackDecomposition S F sets)
    (T : DefinableTriangulation S (prefixProjection n 1 F) D.supportedBaseCarriers baseVertices) where
  support : SimplexFace T.complex → {b // b ∈ D.base.cells}
  into_support : ∀ s, MapsTo T.map s.interior (support s).val.carrier
  positive : ∀ s, 0 < D.size (support s)
  cutData : ∀ s : SimplexFace T.complex,
    ExtendedFrontierSections S (baseFiberPreimage T.complex.space T.map F) s.val (D.size (support s))
  section_eq : ∀ s i, EqOn ((cutData s).cut i) (D.cut (support s) i ∘ T.map) s.interior

namespace PulledBackStacks

variable {S : OMinStructure} {n : ℕ} {F : Set (Rn (n + 1))} {sets : List (Set (Rn (n + 1)))}
    {baseVertices : Rn n → Prop}
    {D : FrontierStackDecomposition S F sets}
    {T : DefinableTriangulation S (prefixProjection n 1 F) D.supportedBaseCarriers baseVertices}
  (R : PulledBackStacks D T)

private def family : SimplexSectionFamily S T.complex (baseFiberPreimage T.complex.space T.map F) where
  size := fun s => D.size (R.support s)
  sections := R.cutData
  size_pos := R.positive

private theorem exists_topCell_for_prism (i : StackPrism R.family) :
    ∃ c ∈ D.top.cells, MapsTo (liftBaseMap T.map) (i.encodedOpen R.family.actualHeights) c.core.carrier := by
  let b := R.support i.face
  let Q := D.stack b
  have hMem {c} (hc : c ∈ Q.cells) : c ∈ D.top.cells := by
    rw [D.cells_eq]
    exact List.mem_flatMap.mpr ⟨b, List.mem_attach _ _, hc⟩
  by_cases hEq : i.lower = i.upper
  · refine ⟨Q.graph i.lower, hMem (Q.mem_cells_iff.mpr (Or.inl ⟨i.lower, rfl⟩)), ?_⟩
    rintro z ⟨⟨x, t⟩, hp, rfl⟩
    rw [appendRealLinearEquiv_apply, liftBaseMap_append]
    refine (Q.mem_graph _ _ _).mpr ⟨R.into_support _ hp.1, ?_⟩
    have hg : t = (R.cutData i.face).cut i.lower x :=
      (hEq.symm ▸ hp.2.1.2).antisymm hp.2.1.1
    exact hg.trans (R.section_eq _ _ hp.1)
  · let g : Fin (D.size b + 1) := ⟨i.upper.val, Nat.lt_succ_of_lt i.upper.isLt⟩
    refine ⟨Q.gap g, hMem (Q.mem_cells_iff.mpr (Or.inr ⟨g, rfl⟩)), ?_⟩
    rintro z ⟨⟨x, t⟩, hp, rfl⟩
    rw [appendRealLinearEquiv_apply, liftBaseMap_append]
    have hx := R.into_support _ hp.1
    have hStrict := D.cut_strictMono b (T.map x) hx
    have hlt : i.lower.val < i.upper.val := i.lower_le_upper.lt_of_ne hEq
    have hAdj := i.upper_le_succ
    have hEqL : (R.cutData i.face).cut i.lower x = D.cut b i.lower (T.map x) :=
      R.section_eq _ i.lower hp.1
    have hEqU : (R.cutData i.face).cut i.upper x = D.cut b i.upper (T.map x) :=
      R.section_eq _ i.upper hp.1
    have hL : D.cut b i.lower (T.map x) < t := hEqL ▸ (hp.2.2 hEq).1
    have hU : t < D.cut b i.upper (T.map x) := hEqU ▸ (hp.2.2 hEq).2
    refine (Q.mem_gap _ _ _).mpr ⟨hx, ?_, ?_⟩
    · intro j hj
      change j.val < i.upper.val at hj
      have hLe : j ≤ i.lower := by change j.val ≤ i.lower.val; omega
      exact (hStrict.monotone hLe).trans_lt hL
    · intro j hj
      exact hU.trans_le (hStrict.monotone (show i.upper ≤ j from hj))

private theorem exists_prism_covering_point {A : Set (Rn (n + 1))}
    (hA : IsCompact A) (hFrontier : fiberFrontier A ⊆ F)
    {z : Rn (n + 1)} (hz : z ∈ baseFiberPreimage T.complex.space T.map A) :
    ∃ i : StackPrism R.family, z ∈ i.encodedOpen R.family.actualHeights := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendRealLinearEquiv n).surjective z
  have hz' : Fin.append x (scalarToRn1 t) ∈ baseFiberPreimage T.complex.space T.map A := by
    simpa only [appendRealLinearEquiv_apply] using hz
  obtain ⟨hx, ht⟩ := fin_append_mem_baseFiberPreimage.mp hz'
  obtain ⟨s, hs, _⟩ := SimplexFace.existsUnique_of_mem_space T.finite_faces hx
  obtain ⟨l, u, hl, hu, hIcc⟩ := realFiber_fiberFrontier_bounds hA
    (show t ∈ realFiber A (T.map x) from ht)
  have hlF : Fin.append x (scalarToRn1 l) ∈ baseFiberPreimage T.complex.space T.map F :=
    fin_append_mem_baseFiberPreimage.mpr ⟨hx, hFrontier hl⟩
  have huF : Fin.append x (scalarToRn1 u) ∈ baseFiberPreimage T.complex.space T.map F :=
    fin_append_mem_baseFiberPreimage.mpr ⟨hx, hFrontier hu⟩
  obtain ⟨a, ha⟩ := ((R.cutData s).frontier_mem x hs l).mp hlF
  obtain ⟨b, hb⟩ := ((R.cutData s).frontier_mem x hs u).mp huF
  have hBounds : t ∈ Icc (R.family.cut s a x) (R.family.cut s b x) := by
    change t ∈ Icc ((R.cutData s).cut a x) ((R.cutData s).cut b x)
    rwa [← ha, ← hb]
  obtain ⟨i, _, hi⟩ := StackPrism.exists_openPart_of_localBounds R.family.actualHeights hs hBounds
  exact ⟨i, mem_image_of_mem _ hi⟩

private theorem prism_subset_of_meets_target {B : Set (Rn (n + 1))} (hB : B ∈ sets)
    (i : StackPrism R.family) {z : Rn (n + 1)} (hz : z ∈ i.encodedOpen R.family.actualHeights)
    (hzB : z ∈ baseFiberPreimage T.complex.space T.map B) :
    i.encodedOpen R.family.actualHeights ⊆ baseFiberPreimage T.complex.space T.map B := by
  obtain ⟨c, hc, hMap⟩ := R.exists_topCell_for_prism i
  have hCell : c.core ∈ D.top.toCdcd.cells := List.mem_map.mpr ⟨c, hc, rfl⟩
  have hz' : liftBaseMap T.map z ∈ B := hzB.2
  have hC : c.core.carrier ⊆ B := by
    rcases D.adapted B (List.mem_cons_of_mem _ hB) c.core hCell with h | h
    · exact h
    · exact (disjoint_left.mp h (hMap hz) hz').elim
  rintro y ⟨⟨x, t⟩, hp, rfl⟩
  rw [appendRealLinearEquiv_apply]
  refine fin_append_mem_baseFiberPreimage.mpr ⟨i.face.hull_subset_space
    (i.face.interior_subset_hull hp.1), ?_⟩
  have ht := hC (hMap (mem_image_of_mem _ hp))
  rwa [appendRealLinearEquiv_apply, liftBaseMap_append] at ht

end PulledBackStacks

/-- Lift a base triangulation through a compact finite-fiber arrangement.
The map on the prefix is the given base chart, and the new vertex condition
holds whenever it holds at the encoded rational heights above each centroid. -/
theorem FrontierStackDecomposition.exists_liftedTriangulation_preservingProjection
    {S : OMinStructure} {n : ℕ} {baseVertices : Rn n → Prop}
    {A F : Set (Rn (n + 1))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (n + 1)))) (hSub : ∀ B ∈ sets, B ⊆ A)
    (hFrontier : fiberFrontier A ⊆ F) (hF : IsCompact F) (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (hProj : prefixProjection n 1 F = prefixProjection n 1 A)
    (D : FrontierStackDecomposition S F (A :: sets))
    (T : DefinableTriangulation S (prefixProjection n 1 F) D.supportedBaseCarriers baseVertices)
    (vertexCondition : Rn (n + 1) → Prop)
    (hCenters : ∀ s : SimplexFace T.complex, ∀ q : ℚ,
      vertexCondition (appendRealLinearEquiv n (s.centroid, (q : ℝ)))) :
    ∃ V : DefinableTriangulation S A sets vertexCondition,
      EqOn (prefixLinearMap n ∘ V.map) (T.map ∘ prefixLinearMap n) V.complex.space ∧
      MapsTo (prefixLinearMap n) V.complex.space T.complex.space := by
  classical
  obtain ⟨b, hMap, hPos, E, hEq⟩ := D.exists_sections_on_triangulation T hF hFinite
  let R : PulledBackStacks D T := ⟨b, hMap, hPos, E, hEq⟩
  let pull := baseFiberPreimage T.complex.space T.map
  let A' := pull A
  let sets' := sets.map pull
  have hpSub {B B' : Set (Rn (n + 1))} (h : B ⊆ B') : pull B ⊆ pull B' := fun _ hz => ⟨hz.1, h hz.2⟩
  have hA' : IsCompact A' := isCompact_baseFiberPreimage T.isCompact_space hCompact T.map_continuous
  have hSub' : ∀ B ∈ sets', B ⊆ A' := by
    intro B hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    exact hpSub (hSub X hX)
  have hCover : ∀ B ∈ A' :: sets', ∀ z ∈ B,
      ∃ i : StackPrism R.family, z ∈ i.encodedOpen R.family.actualHeights ∧
        i.encodedOpen R.family.actualHeights ⊆ B := by
    intro B hB z hz
    change B ∈ (A :: sets).map pull at hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    have hXA : X ⊆ A := by
      rcases List.mem_cons.mp hX with rfl | hX
      · exact Subset.rfl
      · exact hSub X hX
    obtain ⟨i, hi⟩ := R.exists_prism_covering_point hCompact hFrontier (hpSub hXA hz)
    exact ⟨i, hi, R.prism_subset_of_meets_target hX i hi hz⟩
  have hCenters' (i : StackPrism R.family) : vertexCondition (appendRealLinearEquiv n i.center) := by
    obtain ⟨q, hq⟩ := i.center_eq_centroid_rat
    rw [hq]
    exact hCenters i.face q
  obtain ⟨U, hUProj, hUBase⟩ := R.family.exists_definableTriangulation_of_prisms_preservingProjection
    T.finite_faces vertexCondition hCenters' hA'.isClosed sets' hSub' hCover
  have hProj' : prefixProjection n 1 A ⊆ prefixProjection n 1 F := hProj.symm.subset
  have hTargets : ∀ B ∈ sets, ∃ X ∈ sets', B = (liftBaseMap T.map) '' X := by
    intro B hB
    have hBproj : prefixProjection n 1 B ⊆ prefixProjection n 1 F := by
      rintro x ⟨t, ht⟩
      exact hProj' ⟨t, hSub B hB ht⟩
    exact ⟨pull B, List.mem_map.mpr ⟨B, hB, rfl⟩,
      (bijOn_liftBaseMap_baseFiberPreimage T.map_bijective hBproj).image_eq.symm⟩
  obtain ⟨V, hVComplex, hVMap⟩ := U.transport_with_map (S.definableMap_liftBaseMap T.map_definable hA)
    (continuousOn_liftBaseMap T.map_continuous) (bijOn_liftBaseMap_baseFiberPreimage T.map_bijective hProj')
    hTargets
  refine ⟨V, ?_, ?_⟩
  · intro z hz
    rw [hVComplex] at hz
    have hPr : prefixLinearMap n (U.map z) = prefixLinearMap n z := hUProj hz
    rw [hVMap]
    simp only [Function.comp_apply, prefixLinearMap_liftBaseMap, hPr]
  · rw [hVComplex]
    exact hUBase

/-- A compact set with a finite-fiber frontier arrangement can be
triangulated once its projected stacks have a base triangulation. -/
theorem FrontierStackDecomposition.exists_liftedTriangulation {S : OMinStructure} {n : ℕ}
    {A F : Set (Rn (n + 1))} (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (n + 1)))) (hSub : ∀ B ∈ sets, B ⊆ A)
    (hFrontier : frontier A ⊆ F) (hF : IsCompact F) (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (hProj : prefixProjection n 1 F = prefixProjection n 1 A)
    (D : FrontierStackDecomposition S F (A :: sets))
    (T : DefinableTriangulation S (prefixProjection n 1 F) D.supportedBaseCarriers) :
    Nonempty (DefinableTriangulation S A sets) := by
  have hCenters (s : SimplexFace T.complex) (q : ℚ) (j : Fin (n + 1)) :
      ∃ r : ℚ, (r : ℝ) = appendRealLinearEquiv n (s.centroid, (q : ℝ)) j := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [appendRealLinearEquiv_apply, Fin.append_left]
      exact s.centroid_rational T.rational_vertices i
    · intro i
      exact ⟨q, by simp only [appendRealLinearEquiv_apply, Fin.append_right, scalarToRn1]⟩
  obtain ⟨V, _, _⟩ := D.exists_liftedTriangulation_preservingProjection hA hCompact sets hSub
    ((fiberFrontier_subset_frontier A).trans hFrontier) hF hFinite hProj T
    (fun x => ∀ j, ∃ q : ℚ, (q : ℝ) = x j) hCenters
  exact ⟨V⟩

end LeanOMIN
