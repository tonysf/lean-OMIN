import LeanOMIN.Chapter4.CellularTriangulation
import LeanOMIN.Chapter4.ModelPrisms

open Set Function Geometry

namespace LeanOMIN

namespace StackPrism

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  {D : SimplexSectionFamily S K F}

def encodedOpen (H : StackHeights D) (i : StackPrism D) := appendRealLinearEquiv n '' i.openPart H

def encodedClosed (H : StackHeights D) (i : StackPrism D) := appendRealLinearEquiv n '' i.closedPart H

theorem encodedOpen_subset_encodedClosed (H : StackHeights D) (i : StackPrism D) :
    i.encodedOpen H ⊆ i.encodedClosed H :=
  image_mono (i.openPart_subset_closedPart H)

theorem closure_encodedOpen (H : StackHeights D) (i : StackPrism D) :
    closure (i.encodedOpen H) = i.encodedClosed H := by
  change closure ((appendRealLinearEquiv n).toHomeomorph '' i.openPart H) =
    (appendRealLinearEquiv n).toHomeomorph '' i.closedPart H
  rw [← Homeomorph.image_closure, i.closure_openPart H]

theorem encodedClosed_compact (H : StackHeights D) (i : StackPrism D) :
    IsCompact (i.encodedClosed H) :=
  (i.closedPart_compact H).image (appendRealLinearEquiv n).continuous

theorem encodedClosed_definable (H : StackHeights D) (i : StackPrism D) :
    S.Definable (i.encodedClosed H) := by
  change S.Definable (appendRealLinearEquiv n '' i.closedPart H)
  rw [← encodeSet_eq_image_appendRealLinearEquiv]
  exact i.closedPart_definable H

theorem encodedOpen_definable (H : StackHeights D) (i : StackPrism D) :
    S.Definable (i.encodedOpen H) := by
  change S.Definable (appendRealLinearEquiv n '' i.openPart H)
  rw [← encodeSet_eq_image_appendRealLinearEquiv]
  exact i.openPart_definable H

theorem mem_encodedClosed_iff_isFaceOf (H : StackHeights D) {i j : StackPrism D}
    {z : Rn (n + 1)} (hz : z ∈ i.encodedOpen H) :
    z ∈ j.encodedClosed H ↔ i.IsFaceOf j := by
  obtain ⟨p, hp, rfl⟩ := hz
  let e := appendRealLinearEquiv n
  have he : e p ∈ e '' j.closedPart H ↔ p ∈ j.closedPart H :=
    ⟨fun ⟨q, hq, heq⟩ => e.injective heq ▸ hq, fun h => mem_image_of_mem _ h⟩
  exact he.trans (mem_closedPart_iff_isFaceOf H hp)

theorem exists_encodedOpen_of_mem_encodedClosed (H : StackHeights D) (hFinite : K.faces.Finite)
    {i : StackPrism D} {z : Rn (n + 1)} (hz : z ∈ i.encodedClosed H) :
    ∃ j : StackPrism D, z ∈ j.encodedOpen H ∧ j.IsFaceOf i := by
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨j, hj, hjF⟩ := exists_openPart_of_mem_closedPart H hFinite hp
  exact ⟨j, mem_image_of_mem _ hj, hjF⟩

/-- Adjoining the Euclidean encoding to a prism chart preserves exactly the
projection required by the coning argument. -/
theorem exists_encodedModelPrism_chart (hFinite : K.faces.Finite) (i : StackPrism D) :
    let M := D.modelHeights hFinite
    let A := D.actualHeights
    ∃ g : Rn (n + 1) → Rn (n + 1),
      S.DefinableMap (i.encodedClosed M) g ∧ ContinuousOn g (i.encodedClosed M) ∧
      BijOn g (i.encodedClosed M) (i.encodedClosed A) ∧
      BijOn g (i.encodedOpen M) (i.encodedOpen A) ∧
      EqOn (prefixLinearMap n ∘ g) (prefixLinearMap n) (i.encodedClosed M) := by
  let e := appendRealLinearEquiv n
  obtain ⟨g, hg, hgc, hBij, hOpen, hProj⟩ := i.exists_modelPrism_chart hFinite
  refine ⟨e ∘ g ∘ e.symm, (S.definableMap_appendRealConjugate_iff).mp hg,
    continuousOn_appendRealConjugate hgc, bijOn_appendRealConjugate hBij, bijOn_appendRealConjugate hOpen, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  change prefixLinearMap n (e (g (e.symm (e p)))) = prefixLinearMap n (e p)
  rw [e.symm_apply_apply, prefixLinearMap_appendReal, prefixLinearMap_appendReal]
  exact hProj hp

end StackPrism

namespace SimplexSectionFamily

variable {S : OMinStructure} {n : ℕ} {K : SimplicialComplex ℝ (Rn n)} {F : Set (Rn (n + 1))}
  (D : SimplexSectionFamily S K F)

/-- A family of prisms closed under taking faces supplies the model and
target cells of the coning induction. -/
noncomputable def conicCellFamilyWith (hFinite : K.faces.Finite) (P : Set (StackPrism D))
    (hFaces : ∀ ⦃i j⦄, i ∈ P → j.IsFaceOf i → j ∈ P)
    (vertexCondition : Rn (n + 1) → Prop)
    (hCenter : ∀ i : P, vertexCondition (appendRealLinearEquiv n i.val.center)) :
    ConicCellFamily S (prefixLinearMap n) P vertexCondition where
  model := fun i => i.val.encodedClosed (D.modelHeights hFinite)
  modelOpen := fun i => i.val.encodedOpen (D.modelHeights hFinite)
  target := fun i => i.val.encodedClosed D.actualHeights
  targetOpen := fun i => i.val.encodedOpen D.actualHeights
  center := fun i => appendRealLinearEquiv n i.val.center
  rank := fun i => i.val.rank
  face := fun j i => j.val.IsFaceOf i.val
  face_trans := fun hj hk => hj.trans hk
  rank_lt := fun h hn => StackPrism.rank_lt_of_proper_face h (fun he => hn (Subtype.ext he))
  model_open_subset := fun i => i.val.encodedOpen_subset_encodedClosed _
  target_open_subset := fun i => i.val.encodedOpen_subset_encodedClosed _
  model_open_cover := by
    intro i z hz
    obtain ⟨j, hj, hf⟩ := StackPrism.exists_encodedOpen_of_mem_encodedClosed _ hFinite hz
    exact ⟨⟨j, hFaces i.property hf⟩, hj, hf⟩
  target_open_cover := by
    intro i z hz
    obtain ⟨j, hj, hf⟩ := StackPrism.exists_encodedOpen_of_mem_encodedClosed _ hFinite hz
    exact ⟨⟨j, hFaces i.property hf⟩, hj, hf⟩
  model_mem_iff_face := StackPrism.mem_encodedClosed_iff_isFaceOf _
  target_mem_iff_face := StackPrism.mem_encodedClosed_iff_isFaceOf _
  model_compact := fun i => i.val.encodedClosed_compact _
  model_definable := fun i => i.val.encodedClosed_definable _
  modelOpen_definable := fun i => i.val.encodedOpen_definable _
  center_mem_open := fun i => mem_image_of_mem _ (i.val.center_mem_modelOpen hFinite)
  center_rational := hCenter
  model_cone := by
    intro i
    let H := D.modelHeights hFinite
    let e := appendRealLinearEquiv n
    change e '' i.val.closedPart H =
      insert (e i.val.center) (coneOver (e i.val.center) (e '' i.val.closedPart H \ e '' i.val.openPart H))
    rw [← image_diff e.injective, ← appendRealLinearEquiv_image_coneOver, ← image_insert_eq]
    exact congrArg (fun A => e '' A) (i.val.modelPrism_radial hFinite).1
  model_uniqueRays := by
    intro i
    let H := D.modelHeights hFinite
    let e := appendRealLinearEquiv n
    change HasUniqueRays (e i.val.center) (e '' i.val.closedPart H \ e '' i.val.openPart H)
    rw [← image_diff e.injective]
    exact (i.val.modelPrism_radial hFinite).2.appendRealLinearEquiv
  chart := fun i => i.val.exists_encodedModelPrism_chart hFinite

noncomputable def conicCellFamily (hFinite : K.faces.Finite) (P : Set (StackPrism D))
    (hFaces : ∀ ⦃i j⦄, i ∈ P → j.IsFaceOf i → j ∈ P)
    (hRat : ∀ x ∈ K.vertices, ∀ j, ∃ q : ℚ, (q : ℝ) = x j)
    : ConicCellFamily S (prefixLinearMap n) P :=
  D.conicCellFamilyWith hFinite P (fun {_ _} hi h => hFaces hi h) _ (fun i => i.val.center_rational hRat)

/-- A closed union of open stack prisms admits a compatible triangulation
preserving the entire base projection. The vertex condition can be any
predicate that holds at the chosen model centers. -/
theorem exists_definableTriangulation_of_prisms_preservingProjection (hFinite : K.faces.Finite)
    (vertexCondition : Rn (n + 1) → Prop)
    (hCenter : ∀ i : StackPrism D, vertexCondition (appendRealLinearEquiv n i.center))
    {A : Set (Rn (n + 1))} (hClosed : IsClosed A) (sets : List (Set (Rn (n + 1))))
    (hSub : ∀ B ∈ sets, B ⊆ A)
    (hCover : ∀ B ∈ A :: sets, ∀ z ∈ B,
      ∃ i : StackPrism D, z ∈ i.encodedOpen D.actualHeights ∧ i.encodedOpen D.actualHeights ⊆ B) :
    ∃ U : DefinableTriangulation S A sets vertexCondition,
      EqOn (prefixLinearMap n ∘ U.map) (prefixLinearMap n) U.complex.space ∧
      MapsTo (prefixLinearMap n) U.complex.space K.space := by
  classical
  let P := {i : StackPrism D | i.encodedOpen D.actualHeights ⊆ A}
  have hClosedSub (i : P) : i.val.encodedClosed D.actualHeights ⊆ A := by
    rw [← i.val.closure_encodedOpen]
    exact closure_minimal i.property hClosed
  have hFaces {i j : StackPrism D} (hi : i ∈ P) (hF : j.IsFaceOf i) : j ∈ P :=
    fun z hz => hClosedSub ⟨i, hi⟩ ((StackPrism.mem_encodedClosed_iff_isFaceOf _ hz).mpr hF)
  let C := D.conicCellFamilyWith hFinite P (fun {_ _} hi hf => hFaces hi hf) vertexCondition
    (fun i => hCenter i.val)
  letI : Finite (StackPrism D) := StackPrism.finite hFinite
  obtain ⟨T⟩ := C.exists_triangulation
  have hA : (⋃ i : P, C.target i) = A := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hClosedSub i hi
    · intro hz
      obtain ⟨i, hi, hSub⟩ := hCover A List.mem_cons_self z hz
      exact mem_iUnion.mpr ⟨⟨i, hSub⟩, i.encodedOpen_subset_encodedClosed _ hi⟩
  have hToBase : MapsTo (prefixLinearMap n) T.complex.space K.space := by
    intro z hz
    rw [T.space_eq] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨p, hp, rfl⟩ : z ∈ i.val.encodedClosed (D.modelHeights hFinite) := hi
    rw [prefixLinearMap_appendReal]
    exact i.val.face.hull_subset_space hp.1
  refine ⟨{
    complex := T.complex
    finite_faces := T.finite_faces
    rational_vertices := T.vertices_satisfy
    map := T.map
    map_definable := T.definable
    map_continuous := T.continuous
    map_bijective := hA ▸ T.bijective
    adapted := ?_ }, T.projection, hToBase⟩
  intro B hB
  choose 𝒜 h𝒜 hOpen using T.adapted
  let Q : Set (Finset (Rn (n + 1))) :=
    {s | ∃ i : P, C.targetOpen i ⊆ B ∧ s ∈ 𝒜 i}
  refine ⟨Q, fun s hs => ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := hs
    exact h𝒜 i hi
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hSub'⟩ := hCover B (List.mem_cons_of_mem _ hB) z hz
      let i' : P := ⟨i, hSub'.trans (hSub B hB)⟩
      have hI : z ∈ C.targetOpen i' := hi
      rw [hOpen i'] at hI
      obtain ⟨s, hs, w, hw, he⟩ := mem_iUnion₂.mp hI
      exact mem_iUnion₂.mpr ⟨s, ⟨i', hSub', hs⟩, w, hw, he⟩
    · intro hz
      obtain ⟨s, ⟨i, hSub', hi⟩, w, hw, he⟩ := mem_iUnion₂.mp hz
      apply hSub'
      rw [hOpen i]
      exact mem_iUnion₂.mpr ⟨s, hi, w, hw, he⟩

/-- A closed union of open stack prisms and any listed unions of its open
prisms have a compatible finite rational definable triangulation. -/
theorem exists_definableTriangulation_of_prisms (hFinite : K.faces.Finite)
    (hRat : ∀ x ∈ K.vertices, ∀ j, ∃ q : ℚ, (q : ℝ) = x j)
    {A : Set (Rn (n + 1))} (hClosed : IsClosed A) (sets : List (Set (Rn (n + 1))))
    (hSub : ∀ B ∈ sets, B ⊆ A)
    (hCover : ∀ B ∈ A :: sets, ∀ z ∈ B,
      ∃ i : StackPrism D, z ∈ i.encodedOpen D.actualHeights ∧ i.encodedOpen D.actualHeights ⊆ B) :
    Nonempty (DefinableTriangulation S A sets) := by
  obtain ⟨U, _, _⟩ := D.exists_definableTriangulation_of_prisms_preservingProjection hFinite
    (fun x => ∀ j, ∃ q : ℚ, (q : ℝ) = x j) (fun i => i.center_rational hRat) hClosed sets hSub hCover
  exact ⟨U⟩

end SimplexSectionFamily

end LeanOMIN
