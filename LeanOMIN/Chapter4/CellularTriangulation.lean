import LeanOMIN.Chapter4.SimplicialAssembly
import LeanOMIN.Chapter4.SimplexFaces
import LeanOMIN.Chapter4.TriangulationCorrection
import LeanOMIN.Chapter4.TriangulationGluing

open Set Function Geometry

namespace LeanOMIN

/-- A finite family of parallel model and target cells, with conical models
and preliminary charts preserving a linear projection. -/
structure ConicCellFamily (S : OMinStructure) {n m : ℕ} (L : Rn n →ₗ[ℝ] Rn m)
    (ι : Type*) (vertexCondition : Rn n → Prop := fun x => ∀ j, ∃ q : ℚ, (q : ℝ) = x j) where
  model : ι → Set (Rn n)
  modelOpen : ι → Set (Rn n)
  target : ι → Set (Rn n)
  targetOpen : ι → Set (Rn n)
  center : ι → Rn n
  rank : ι → ℕ
  face : ι → ι → Prop
  face_trans : ∀ {i j k}, face i j → face j k → face i k
  rank_lt : ∀ {i j}, face i j → i ≠ j → rank i < rank j
  model_open_subset : ∀ i, modelOpen i ⊆ model i
  target_open_subset : ∀ i, targetOpen i ⊆ target i
  model_open_cover : ∀ i x, x ∈ model i → ∃ j, x ∈ modelOpen j ∧ face j i
  target_open_cover : ∀ i x, x ∈ target i → ∃ j, x ∈ targetOpen j ∧ face j i
  model_mem_iff_face : ∀ {i j x}, x ∈ modelOpen j → (x ∈ model i ↔ face j i)
  target_mem_iff_face : ∀ {i j x}, x ∈ targetOpen j → (x ∈ target i ↔ face j i)
  model_compact : ∀ i, IsCompact (model i)
  model_definable : ∀ i, S.Definable (model i)
  modelOpen_definable : ∀ i, S.Definable (modelOpen i)
  center_mem_open : ∀ i, center i ∈ modelOpen i
  center_rational : ∀ i, vertexCondition (center i)
  model_cone : ∀ i, model i = insert (center i) (coneOver (center i) (model i \ modelOpen i))
  model_uniqueRays : ∀ i, HasUniqueRays (center i) (model i \ modelOpen i)
  chart : ∀ i, ∃ θ : Rn n → Rn n, S.DefinableMap (model i) θ ∧ ContinuousOn θ (model i) ∧
    BijOn θ (model i) (target i) ∧ BijOn θ (modelOpen i) (targetOpen i) ∧ EqOn (L ∘ θ) L (model i)

namespace ConicCellFamily

variable {S : OMinStructure} {n m : ℕ} {L : Rn n →ₗ[ℝ] Rn m} {ι : Type*}
  {vertexCondition : Rn n → Prop} (C : ConicCellFamily S L ι vertexCondition)

theorem center_allowed (i : ι) : vertexCondition (C.center i) :=
  C.center_rational i

private def modelBoundary (i : ι) := C.model i \ C.modelOpen i
private def targetBoundary (i : ι) := C.target i \ C.targetOpen i

private theorem targetOpen_disjoint {i j : ι} (h : i ≠ j) :
    Disjoint (C.targetOpen i) (C.targetOpen j) := by
  apply disjoint_left.mpr
  intro x hi hj
  have hij := (C.target_mem_iff_face hi).mp (C.target_open_subset j hj)
  have hji := (C.target_mem_iff_face hj).mp (C.target_open_subset i hi)
  exact (C.rank_lt hij h).not_gt (C.rank_lt hji h.symm)

private theorem model_subset_of_face {i j : ι} (h : C.face i j) :
    C.model i ⊆ C.model j := by
  intro x hx
  obtain ⟨k, hk, hki⟩ := C.model_open_cover i x hx
  exact (C.model_mem_iff_face hk).mpr (C.face_trans hki h)

private theorem mem_modelBoundary_of_proper_face {i j : ι}
    (h : C.face i j) (hne : i ≠ j) : C.model i ⊆ C.modelBoundary j :=
  fun _ hx => ⟨C.model_subset_of_face h hx, fun hx' =>
    (C.rank_lt h hne).not_gt (C.rank_lt ((C.model_mem_iff_face hx').mp hx) hne.symm)⟩

private theorem modelBoundary_eq_iUnion_model (i : ι) :
    C.modelBoundary i = ⋃ j : {j // C.face j i ∧ j ≠ i}, C.model j.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hjF⟩ := C.model_open_cover i x hx.1
    have hne : j ≠ i := fun e => hx.2 (e ▸ hj)
    exact mem_iUnion.mpr ⟨⟨j, hjF, hne⟩, C.model_open_subset j hj⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact C.mem_modelBoundary_of_proper_face j.property.1 j.property.2 hj

private theorem modelBoundary_eq_iUnion_open (i : ι) :
    C.modelBoundary i = ⋃ j : {j // C.face j i ∧ j ≠ i}, C.modelOpen j.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hjF⟩ := C.model_open_cover i x hx.1
    exact mem_iUnion.mpr ⟨⟨j, hjF, fun he => hx.2 (he ▸ hj)⟩, hj⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact C.mem_modelBoundary_of_proper_face j.property.1 j.property.2 (C.model_open_subset j.val hj)

private theorem targetBoundary_eq_iUnion_open (i : ι) :
    C.targetBoundary i = ⋃ j : {j // C.face j i ∧ j ≠ i}, C.targetOpen j.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hjF⟩ := C.target_open_cover i x hx.1
    exact mem_iUnion.mpr ⟨⟨j, hjF, fun he => hx.2 (he ▸ hj)⟩, hj⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine ⟨(C.target_mem_iff_face hj).mpr j.property.1, ?_⟩
    intro hi
    exact disjoint_left.mp (C.targetOpen_disjoint j.property.2) hj hi

private theorem modelBoundary_definable (i : ι) : S.Definable (C.modelBoundary i) :=
  S.definable_inter (C.model_definable i) (S.definable_compl (C.modelOpen_definable i))

private theorem modelBoundary_compact [Finite ι] (i : ι) : IsCompact (C.modelBoundary i) := by
  rw [C.modelBoundary_eq_iUnion_model]
  exact isCompact_iUnion (fun j => C.model_compact j.val)

private theorem bijOn_sdiff {α β : Type*} {f : α → β} {A A' : Set α} {B B' : Set β}
    (h : BijOn f A B) (h' : BijOn f A' B') (hSub : A' ⊆ A) :
    BijOn f (A \ A') (B \ B') := by
  refine ⟨?_, h.injOn.mono diff_subset, ?_⟩
  · intro x hx
    refine ⟨h.mapsTo hx.1, ?_⟩
    intro hy
    obtain ⟨y, hy, he⟩ := h'.surjOn hy
    exact hx.2 ((h.injOn (hSub hy) hx.1 he) ▸ hy)
  · intro y hy
    obtain ⟨x, hx, he⟩ := h.surjOn hy.1
    exact ⟨x, ⟨hx, fun hx' => hy.2 (he ▸ h'.mapsTo hx')⟩, he⟩

private theorem bijOn_iUnion_of_disjoint_targets {α β κ : Type*} {f : α → β}
    {A : κ → Set α} {B : κ → Set β} (h : ∀ i, BijOn f (A i) (B i))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j)) :
    BijOn f (⋃ i, A i) (⋃ i, B i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (h i).mapsTo hi⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hDisj hn) ((h i).mapsTo hi) (he.symm ▸ (h j).mapsTo hj)
    subst j
    exact (h i).injOn hi hj he
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, he⟩ := (h i).surjOn hi
    exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, he⟩

private def modelBelow (d : ℕ) := ⋃ i : {i // C.rank i < d}, C.model i.val
private def targetBelow (d : ℕ) := ⋃ i : {i // C.rank i < d}, C.target i.val

/-- A triangulation of the cells of rank below a fixed integer. Each closed
model cell is covered by simplices contained in that cell. -/
private structure PartialTriangulation (d : ℕ) where
  complex : SimplicialComplex ℝ (Rn n)
  finite_faces : complex.faces.Finite
  vertices_satisfy : ∀ s ∈ complex.faces, ∀ x ∈ s, vertexCondition x
  space_eq : complex.space = C.modelBelow d
  face_cover : ∀ i, C.rank i < d → ∀ x ∈ C.model i,
    ∃ s ∈ complex.faces, x ∈ convexHull ℝ (s : Set (Rn n)) ∧ convexHull ℝ (s : Set (Rn n)) ⊆ C.model i
  map : Rn n → Rn n
  definable : S.DefinableMap complex.space map
  continuous : ContinuousOn map complex.space
  map_open : ∀ i, C.rank i < d → BijOn map (C.modelOpen i) (C.targetOpen i)
  projection : EqOn (L ∘ map) L complex.space

private theorem exists_partial_zero : Nonempty (C.PartialTriangulation 0) := by
  have hEmpty : C.modelBelow 0 = ∅ := by
    ext x
    simp [modelBelow]
  refine ⟨{ complex := ⊥
            finite_faces := Set.finite_empty
            vertices_satisfy := fun _ h => (Set.notMem_empty _ h).elim
            space_eq := SimplicialComplex.space_bot.trans hEmpty.symm
            face_cover := fun _ h => (Nat.not_lt_zero _ h).elim
            map := fun _ => 0
            definable := ?_
            continuous := continuous_const.continuousOn
            map_open := fun _ h => (Nat.not_lt_zero _ h).elim
            projection := ?_ }⟩
  · rw [SimplicialComplex.space_bot]
    exact S.definable_const ∅ 0 S.definable_empty
  · rw [SimplicialComplex.space_bot]
    exact fun _ h => (Set.notMem_empty _ h).elim

private theorem boundary_subset_old {d : ℕ} (P : C.PartialTriangulation d) (i : ι)
    (hi : C.rank i = d) : C.modelBoundary i ⊆ P.complex.space := by
  rw [P.space_eq, C.modelBoundary_eq_iUnion_model]
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨j.val, hi ▸ C.rank_lt j.property.1 j.property.2⟩, hj⟩

private theorem boundary_face_cover {d : ℕ} (P : C.PartialTriangulation d) (i : ι)
    (hi : C.rank i = d) : ∀ x ∈ C.modelBoundary i, ∃ s ∈ P.complex.faces,
      x ∈ convexHull ℝ (s : Set (Rn n)) ∧ convexHull ℝ (s : Set (Rn n)) ⊆ C.modelBoundary i := by
  rw [C.modelBoundary_eq_iUnion_model]
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨s, hs, hxs, hSub⟩ := P.face_cover j.val (hi ▸ C.rank_lt j.property.1 j.property.2) x hj
  exact ⟨s, hs, hxs, hSub.trans (subset_iUnion (fun j : {j // C.face j i ∧ j ≠ i} =>
    C.model j.val) j)⟩

private theorem exists_attached_chart [Finite ι] {d : ℕ} (P : C.PartialTriangulation d)
    (i : ι) (hi : C.rank i = d) :
    ∃ g : Rn n → Rn n, S.DefinableMap (C.model i) g ∧ ContinuousOn g (C.model i) ∧
      BijOn g (C.modelOpen i) (C.targetOpen i) ∧
      EqOn g P.map (C.modelBoundary i) ∧ EqOn (L ∘ g) L (C.model i) := by
  classical
  obtain ⟨θ, hθ, hθc, hθbij, hθopen, hProjθ⟩ := C.chart i
  let B := C.modelBoundary i
  let T := C.targetBoundary i
  have hSub : B ⊆ P.complex.space := C.boundary_subset_old P i hi
  have hOldB : BijOn P.map B T := by
    change BijOn P.map (C.modelBoundary i) (C.targetBoundary i)
    rw [C.modelBoundary_eq_iUnion_open, C.targetBoundary_eq_iUnion_open]
    apply bijOn_iUnion_of_disjoint_targets
    · intro j
      exact P.map_open j.val (hi ▸ C.rank_lt j.property.1 j.property.2)
    · intro j k hNe
      exact C.targetOpen_disjoint (fun he => hNe (Subtype.ext he))
  by_cases hNe : B.Nonempty
  · have hCenter : C.center i ∈ coneOver (C.center i) B := by
      obtain ⟨x, hx⟩ := hNe
      exact ⟨(0, x), ⟨⟨le_rfl, zero_le_one⟩, hx⟩, conePoint_zero _ _⟩
    have hCone : C.model i = coneOver (C.center i) B :=
      (C.model_cone i).trans (insert_eq_of_mem hCenter)
    have hθB : BijOn θ B T :=
      bijOn_sdiff hθbij hθopen (C.model_open_subset i)
    have hDefB := C.modelBoundary_definable i
    obtain ⟨g, hg, hgc, hBij, hAgree, hProj⟩ := S.exists_definable_coneCell_correction L
      hDefB (C.modelBoundary_compact i) (fun h => h.2 (C.center_mem_open i)) (C.model_uniqueRays i)
      (hCone ▸ hθ) (hCone ▸ hθc) (hCone ▸ hθbij) hθB
      (S.definable_restrict hSub hDefB P.definable) (P.continuous.mono hSub) hOldB
      (hCone ▸ hProjθ) (fun _ hx => P.projection (hSub hx))
    have hGB : BijOn g B T := hOldB.congr hAgree.symm
    have hO := bijOn_sdiff (hCone.symm ▸ hBij : BijOn g (C.model i) (C.target i)) hGB
      (diff_subset : B ⊆ C.model i)
    have hEqM : C.model i \ B = C.modelOpen i :=
      diff_diff_cancel_left (C.model_open_subset i)
    have hEqT : C.target i \ T = C.targetOpen i :=
      diff_diff_cancel_left (C.target_open_subset i)
    rw [hEqM, hEqT] at hO
    exact ⟨g, hCone.symm ▸ hg, hCone.symm ▸ hgc, hO, hAgree, hCone.symm ▸ hProj⟩
  · exact ⟨θ, hθ, hθc, hθopen, fun _ hx => (hNe ⟨_, hx⟩).elim, hProjθ⟩

private structure Attachment {d : ℕ} (P : C.PartialTriangulation d) (i : ι) where
  complex : SimplicialComplex ℝ (Rn n)
  finite_faces : complex.faces.Finite
  vertices_satisfy : ∀ s ∈ complex.faces, ∀ x ∈ s, vertexCondition x
  space_eq : complex.space = C.model i
  contains_boundary_face : ∀ s ∈ P.complex.faces,
    convexHull ℝ (s : Set (Rn n)) ⊆ C.modelBoundary i → s ∈ complex.faces
  map : Rn n → Rn n
  definable : S.DefinableMap (C.model i) map
  continuous : ContinuousOn map (C.model i)
  map_open : BijOn map (C.modelOpen i) (C.targetOpen i)
  boundary_agree : EqOn map P.map (C.modelBoundary i)
  projection : EqOn (L ∘ map) L (C.model i)

private theorem exists_attachment [Finite ι] {d : ℕ} (P : C.PartialTriangulation d)
    (i : ι) (hi : C.rank i = d) : Nonempty (C.Attachment P i) := by
  classical
  let B := C.modelBoundary i
  let KB := restrictSimplicialComplex P.complex B
  have hKB : KB.space = B := restrictSimplicialComplex_space_eq _ _ (C.boundary_face_cover P i hi)
  have hCenter : C.center i ∉ B := fun h => h.2 (C.center_mem_open i)
  obtain ⟨N, hFaces, hSpace⟩ := exists_simplicialCone_of_uniqueRays KB (C.center i)
    (hKB.symm ▸ hCenter) (hKB.symm ▸ C.model_uniqueRays i)
  have hFin : N.faces.Finite := by
    have hBf : KB.faces.Finite := P.finite_faces.subset (fun _ h => h.1)
    have hSf : ({({C.center i} : Finset (Rn n))} : Set (Finset (Rn n))).Finite :=
      Set.finite_singleton _
    have hTotal := (hBf.union hSf).union (hBf.image (insert (C.center i)))
    apply hTotal.subset
    intro s hs
    rcases (hFaces s).mp hs with hb | he | ⟨t, ht, he⟩
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr he)
    · exact Or.inr ⟨t, ht, he.symm⟩
  have hVertices : ∀ s ∈ N.faces, ∀ x ∈ s, vertexCondition x := by
    intro s hs x hx
    rcases (hFaces s).mp hs with hb | rfl | ⟨t, ht, rfl⟩
    · exact P.vertices_satisfy s hb.1 x hx
    · obtain rfl := Finset.mem_singleton.mp hx
      exact C.center_allowed i
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact C.center_allowed i
      · exact P.vertices_satisfy t ht.1 x hx
  have hSpace' : N.space = C.model i := by
    rw [hSpace, hKB, C.model_cone i]
    rfl
  obtain ⟨g, hg, hgc, hOpen, hAgree, hProj⟩ := C.exists_attached_chart P i hi
  exact ⟨⟨N, hFin, hVertices, hSpace', fun s hs hSub => (hFaces s).mpr (Or.inl ⟨hs, hSub⟩),
    g, hg, hgc, hOpen, hAgree, hProj⟩⟩

private theorem mem_boundary_of_mem_models {i j : ι} {x : Rn n}
    (hLe : C.rank i ≤ C.rank j) (hne : i ≠ j) (hi : x ∈ C.model i) (hj : x ∈ C.model j) :
    x ∈ C.modelBoundary j := by
  refine ⟨hj, fun ho => ?_⟩
  exact (C.rank_lt ((C.model_mem_iff_face ho).mp hi) hne.symm).not_ge hLe

private theorem exists_partial_succ [Finite ι] {d : ℕ} (P : C.PartialTriangulation d) :
    Nonempty (C.PartialTriangulation (d + 1)) := by
  classical
  let J := {i // C.rank i = d}
  let Q (i : J) := Classical.choice (C.exists_attachment P i.val i.property)
  let complex : Option J → SimplicialComplex ℝ (Rn n) :=
    fun i => i.elim P.complex (fun i => (Q i).complex)
  let domain : Option J → Set (Rn n) :=
    fun i => i.elim P.complex.space (fun i => C.model i.val)
  have hSpace : ∀ i, (complex i).space = domain i := by
    rintro (_ | i)
    · rfl
    · exact (Q i).space_eq
  have hModelMem {i : J} {x : Rn n} (hx : x ∈ (complex (some i)).space) : x ∈ C.model i.val :=
    (hSpace (some i) ▸ hx : x ∈ domain (some i))
  have hBoundaryIn {i : J} {x : Rn n} (hOld : x ∈ P.complex.space)
      (hNew : x ∈ C.model i.val) : x ∈ C.modelBoundary i.val := by
    rw [P.space_eq] at hOld
    obtain ⟨j, hj⟩ := mem_iUnion.mp hOld
    have hlt : C.rank j.val < C.rank i.val := i.property.symm ▸ j.property
    exact C.mem_boundary_of_mem_models hlt.le (fun he => hlt.ne (congrArg C.rank he)) hj hNew
  have hShare {i j : J} {x : Rn n} (hNe : i ≠ j)
      (hi : x ∈ C.model i.val) (hj : x ∈ C.model j.val) :
      ∃ s ∈ P.complex.faces, x ∈ convexHull ℝ (s : Set (Rn n)) ∧
        convexHull ℝ (s : Set (Rn n)) ⊆ C.modelBoundary i.val ∧
        convexHull ℝ (s : Set (Rn n)) ⊆ C.modelBoundary j.val := by
    obtain ⟨k, hk, hki⟩ := C.model_open_cover i.val x hi
    have hkj := (C.model_mem_iff_face hk).mp hj
    have hRank := i.property.trans j.property.symm
    have hne : i.val ≠ j.val := fun he => hNe (Subtype.ext he)
    have hki' : k ≠ i.val := fun he =>
      (C.mem_boundary_of_mem_models hRank.ge hne.symm hj hi).2 (he ▸ hk)
    have hkj' : k ≠ j.val := fun he =>
      (C.mem_boundary_of_mem_models hRank.le hne hi hj).2 (he ▸ hk)
    obtain ⟨s, hs, hxs, hSub⟩ := P.face_cover k (i.property ▸ C.rank_lt hki hki') x (C.model_open_subset k hk)
    exact ⟨s, hs, hxs, hSub.trans (C.mem_modelBoundary_of_proper_face hki hki'),
      hSub.trans (C.mem_modelBoundary_of_proper_face hkj hkj')⟩
  have hMeet (i j : Option J) (x : Rn n) (hi : x ∈ (complex i).space) (hj : x ∈ (complex j).space) :
      ∃ s ∈ (complex i).faces ∩ (complex j).faces, x ∈ convexHull ℝ (s : Set (Rn n)) := by
    have hMeetOld (i : J) (hOld : x ∈ P.complex.space) (hNew : x ∈ C.model i.val) :
        ∃ s, s ∈ P.complex.faces ∧ s ∈ (Q i).complex.faces ∧ x ∈ convexHull ℝ (s : Set (Rn n)) := by
      obtain ⟨s, hs, hxs, hSub⟩ := C.boundary_face_cover P i.val i.property x (hBoundaryIn hOld hNew)
      exact ⟨s, hs, (Q i).contains_boundary_face s hs hSub, hxs⟩
    cases i with
    | none =>
      cases j with
      | none =>
        obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hi
        exact ⟨s, ⟨hs, hs⟩, hx⟩
      | some j =>
        obtain ⟨s, hs, ht, hx⟩ := hMeetOld j hi (hModelMem hj)
        exact ⟨s, ⟨hs, ht⟩, hx⟩
    | some i =>
      cases j with
      | none =>
        obtain ⟨s, hs, ht, hx⟩ := hMeetOld i hj (hModelMem hi)
        exact ⟨s, ⟨ht, hs⟩, hx⟩
      | some j =>
        by_cases he : i = j
        · subst j
          obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hi
          exact ⟨s, ⟨hs, hs⟩, hx⟩
        · obtain ⟨s, hs, hxs, hSI, hSJ⟩ := hShare he (hModelMem hi) (hModelMem hj)
          exact ⟨s, ⟨(Q i).contains_boundary_face s hs hSI, (Q j).contains_boundary_face s hs hSJ⟩, hxs⟩
  obtain ⟨K, hF, hK⟩ := exists_simplicialComplex_iUnion complex hMeet
  have hKspace : K.space = ⋃ i, domain i := by
    simp only [hK, hSpace]
  have hAll : (⋃ i, domain i) = C.modelBelow (d + 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none =>
        change x ∈ P.complex.space at hi
        rw [P.space_eq] at hi
        obtain ⟨j, hj⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨⟨j.val, j.property.trans (Nat.lt_succ_self d)⟩, hj⟩
      | some i =>
        exact mem_iUnion.mpr ⟨⟨i.val, i.property.symm ▸ Nat.lt_succ_self d⟩, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hlt : C.rank i.val < d
      · refine mem_iUnion.mpr ⟨none, ?_⟩
        change x ∈ P.complex.space
        rw [P.space_eq]
        exact mem_iUnion.mpr ⟨⟨i.val, hlt⟩, hi⟩
      · exact mem_iUnion.mpr ⟨some ⟨i.val, by have := i.property; omega⟩, hi⟩
  let f : Option J → Rn n → Rn n := fun i => i.elim P.map (fun i => (Q i).map)
  have hClosed : ∀ i, IsClosed (domain i) := by
    rintro (_ | i)
    · exact (P.finite_faces.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
    · exact (C.model_compact i.val).isClosed
  have hDef : ∀ i, S.DefinableMap (domain i) (f i) := by
    rintro (_ | i)
    · exact P.definable
    · exact (Q i).definable
  have hCont : ∀ i, ContinuousOn (f i) (domain i) := by
    rintro (_ | i)
    · exact P.continuous
    · exact (Q i).continuous
  have hAgree : ∀ i j, EqOn (f i) (f j) (domain i ∩ domain j) := by
    rintro (_ | i) (_ | j) x ⟨hi, hj⟩
    · rfl
    · exact ((Q j).boundary_agree (hBoundaryIn hi hj)).symm
    · exact (Q i).boundary_agree (hBoundaryIn hj hi)
    · by_cases he : i = j
      · subst j
        rfl
      · have hRank := i.property.trans j.property.symm
        have hne : i.val ≠ j.val := fun h => he (Subtype.ext h)
        have hiB := C.mem_boundary_of_mem_models hRank.ge hne.symm hj hi
        have hjB := C.mem_boundary_of_mem_models hRank.le hne hi hj
        exact ((Q i).boundary_agree hiB).trans ((Q j).boundary_agree hjB).symm
  obtain ⟨g, hg, hgc, hEq⟩ := S.exists_definableMap_glue_finite_closed hClosed hDef hCont hAgree
  have hFin : K.faces.Finite := by
    rw [hF]
    apply Set.finite_iUnion
    rintro (_ | i)
    · exact P.finite_faces
    · exact (Q i).finite_faces
  have hVertices : ∀ s ∈ K.faces, ∀ x ∈ s, vertexCondition x := by
    intro s hs
    rw [hF] at hs
    obtain ⟨_ | i, hi⟩ := mem_iUnion.mp hs
    · exact P.vertices_satisfy s hi
    · exact (Q i).vertices_satisfy s hi
  refine ⟨{ complex := K, finite_faces := hFin, vertices_satisfy := hVertices, space_eq := hKspace.trans hAll
            face_cover := ?_, map := g, definable := hKspace.symm ▸ hg,
            continuous := hKspace.symm ▸ hgc, map_open := ?_, projection := ?_ }⟩
  · intro i hi x hx
    by_cases hlt : C.rank i < d
    · obtain ⟨s, hs, hxs, hSub⟩ := P.face_cover i hlt x hx
      exact ⟨s, hF.symm ▸ mem_iUnion.mpr ⟨none, hs⟩, hxs, hSub⟩
    · let j : J := ⟨i, by omega⟩
      have hx' : x ∈ (Q j).complex.space := (Q j).space_eq.symm ▸ hx
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx'
      exact ⟨s, hF.symm ▸ mem_iUnion.mpr ⟨some j, hs⟩, hxs,
        (Q j).space_eq ▸ SimplicialComplex.convexHull_subset_space hs⟩
  · intro i hi
    by_cases hlt : C.rank i < d
    · have hSub : C.modelOpen i ⊆ P.complex.space := by
        intro x hx
        rw [P.space_eq]
        exact mem_iUnion.mpr ⟨⟨i, hlt⟩, C.model_open_subset i hx⟩
      exact (P.map_open i hlt).congr ((hEq none).mono hSub).symm
    · let j : J := ⟨i, by omega⟩
      exact (Q j).map_open.congr ((hEq (some j)).mono (C.model_open_subset i)).symm
  · intro x hx
    rw [hKspace] at hx
    obtain ⟨_ | i, hi⟩ := mem_iUnion.mp hx
    · exact (congrArg L (hEq none hi)).trans (P.projection hi)
    · exact (congrArg L (hEq (some i) hi)).trans ((Q i).projection hi)

private theorem exists_partial [Finite ι] (d : ℕ) : Nonempty (C.PartialTriangulation d) := by
  induction d with
  | zero => exact C.exists_partial_zero
  | succ d ih =>
    obtain ⟨P⟩ := ih
    exact C.exists_partial_succ P

private theorem modelOpen_disjoint {i j : ι} (h : i ≠ j) :
    Disjoint (C.modelOpen i) (C.modelOpen j) := by
  apply disjoint_left.mpr
  intro x hi hj
  have hij := (C.model_mem_iff_face hi).mp (C.model_open_subset j hj)
  have hji := (C.model_mem_iff_face hj).mp (C.model_open_subset i hi)
  exact (C.rank_lt hij h).not_gt (C.rank_lt hji h.symm)

/-- Every target cell is a union of images of open simplices in the assembled
rational triangulation. -/
structure Triangulation where
  complex : SimplicialComplex ℝ (Rn n)
  finite_faces : complex.faces.Finite
  rational_vertices : ∀ x ∈ complex.vertices, vertexCondition x
  space_eq : complex.space = ⋃ i, C.model i
  map : Rn n → Rn n
  definable : S.DefinableMap complex.space map
  continuous : ContinuousOn map complex.space
  bijective : BijOn map complex.space (⋃ i, C.target i)
  projection : EqOn (L ∘ map) L complex.space
  adapted : ∀ i, ∃ faces ⊆ complex.faces,
    C.targetOpen i = ⋃ s ∈ faces, map '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))

theorem Triangulation.vertices_satisfy {C : ConicCellFamily S L ι vertexCondition} (T : C.Triangulation) :
    ∀ x ∈ T.complex.vertices, vertexCondition x :=
  T.rational_vertices

/-- Coste's finite-dimensional assembly of conical model cells. Each rank
is attached along the simplicial boundary assembled at earlier ranks. -/
theorem exists_triangulation [Finite ι] : Nonempty C.Triangulation := by
  classical
  obtain ⟨d, hd⟩ := (Set.finite_range C.rank).bddAbove
  have hBound (i : ι) : C.rank i < d + 1 := Nat.lt_succ_of_le (hd (mem_range_self i))
  obtain ⟨P⟩ := C.exists_partial (d + 1)
  have hAll : P.complex.space = ⋃ i, C.model i := by
    rw [P.space_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.val, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i, hBound i⟩, hi⟩
  have hModel : P.complex.space = ⋃ i, C.modelOpen i := by
    rw [hAll]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj, _⟩ := C.model_open_cover i x hi
      exact mem_iUnion.mpr ⟨j, hj⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, C.model_open_subset i hi⟩
  have hTarget : (⋃ i, C.target i) = ⋃ i, C.targetOpen i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj, _⟩ := C.target_open_cover i x hi
      exact mem_iUnion.mpr ⟨j, hj⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, C.target_open_subset i hi⟩
  have hBij : BijOn P.map P.complex.space (⋃ i, C.target i) := by
    rw [hModel, hTarget]
    exact bijOn_iUnion_of_disjoint_targets (fun i => P.map_open i (hBound i)) (fun _ _ h => C.targetOpen_disjoint h)
  have hHull {s : SimplexFace P.complex} {x : Rn n} {i : ι}
      (hs : x ∈ s.interior) (hx : x ∈ C.model i) : s.hull ⊆ C.model i := by
    obtain ⟨t, ht, hxt, hSub⟩ := P.face_cover i (hBound i) x hx
    let t' : SimplexFace P.complex := ⟨t, ht⟩
    exact (SimplexFace.hull_mono (s := s) (t := t')
      (SimplexFace.subset_of_mem_interior_of_mem_hull hs hxt)).trans hSub
  have hOpen (s : SimplexFace P.complex) : ∃ i, s.interior ⊆ C.modelOpen i := by
    let x := s.centroid
    have hx : x ∈ s.interior := s.centroid_mem_interior
    have hxSpace : x ∈ P.complex.space := s.hull_subset_space (s.interior_subset_hull hx)
    rw [hModel] at hxSpace
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxSpace
    refine ⟨i, ?_⟩
    intro y hy
    have hyi : y ∈ C.model i := hHull hx (C.model_open_subset i hxi) (s.interior_subset_hull hy)
    obtain ⟨j, hyj, hji⟩ := C.model_open_cover i y hyi
    have hxj : x ∈ C.model j := hHull hy (C.model_open_subset j hyj) (s.interior_subset_hull hx)
    have hij := (C.model_mem_iff_face hxi).mp hxj
    have hEq : i = j := by
      by_contra hNe
      exact (C.rank_lt hij hNe).not_gt (C.rank_lt hji (fun he => hNe he.symm))
    exact hEq.symm ▸ hyj
  refine ⟨{
    complex := P.complex
    finite_faces := P.finite_faces
    rational_vertices := fun x hx => P.vertices_satisfy {x} hx x (Finset.mem_singleton_self _)
    space_eq := hAll
    map := P.map
    definable := P.definable
    continuous := P.continuous
    bijective := hBij
    projection := P.projection
    adapted := ?_ }⟩
  intro i
  let faces := {s ∈ P.complex.faces | intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) ⊆ C.modelOpen i}
  refine ⟨faces, fun _ hs => hs.1, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, he⟩ := (P.map_open i (hBound i)).surjOn hy
    have hxSpace : x ∈ P.complex.space := hModel.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    obtain ⟨s, hs, _⟩ := SimplexFace.existsUnique_of_mem_space P.finite_faces hxSpace
    obtain ⟨j, hj⟩ := hOpen s
    have hEq : i = j := by
      by_contra hn
      exact disjoint_left.mp (C.modelOpen_disjoint hn) hx (hj hs)
    have hF : s.val ∈ faces := ⟨s.property, hEq.symm ▸ hj⟩
    exact mem_iUnion₂.mpr ⟨s.val, hF, x, hs, he⟩
  · intro hy
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    exact (P.map_open i (hBound i)).mapsTo (hs.2 hx)

end ConicCellFamily

end LeanOMIN
