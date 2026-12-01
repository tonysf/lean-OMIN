import LeanOMIN.Chapter5.HardtReduction
import LeanOMIN.Chapter5.UnitCubeCoordinates

/-!
# Compactification in the Hardt reduction

Compress every real fiber into the unit cube and include its image as a
selected subfamily of the closure. A compatible trivialization of that
closure gives one of the original family.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableFamilyTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X Z : Set (Rn m × Rn n)}
  {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

/-- A trivialization of a family restricts to a subfamily with which it is compatible. -/
def restrictToCompatiblePart {W : Option ι → Set (Rn m × Rn n)}
    (T : DefinableFamilyTrivialization S Z W C) (hC : S.Definable C)
    (hPartDef : DefinableSetOf S.Definable (W none)) (hPartSub : W none ⊆ Z) :
    DefinableFamilyTrivialization S (W none) (fun i => W (some i)) C where
  model := T.modelParts none
  definable_model := T.definable_modelParts none
  modelParts i := T.modelParts (some i) ∩ T.modelParts none
  definable_modelParts i := S.definable_inter (T.definable_modelParts _) (T.definable_modelParts _)
  modelParts_subset _ := inter_subset_right
  homeomorph := T.homeomorph.restrict (fun _ h => ⟨h.1, T.modelParts_subset none h.2⟩)
    (fun _ h => ⟨h.1, hPartSub h.2⟩) (S.definable_prod hC (T.definable_modelParts none))
    (definable_restrictFamily hPartDef hC) fun q hq => by
      change (T.homeomorph.forward q).1 ∈ C ∧ T.homeomorph.forward q ∈ W none ↔
        q.1 ∈ C ∧ q.2 ∈ T.modelParts none
      rw [T.preserves_base q hq, T.compatible none q hq]
  preserves_base := fun q hq => T.preserves_base q ⟨hq.1, T.modelParts_subset none hq.2⟩
  compatible := fun i q hq => by
    change T.homeomorph.forward q ∈ W (some i) ↔ q.2 ∈ T.modelParts (some i) ∩ T.modelParts none
    rw [T.compatible (some i) q ⟨hq.1, T.modelParts_subset none hq.2⟩]
    exact ⟨fun h => ⟨h, hq.2⟩, fun h => h.1⟩

/-- Transfer a trivialization back through a definable homeomorphism preserving the parameter. -/
def transportTarget (e : DefinableHomeomorph S X Z) (hFirst : ∀ q ∈ X, (e.forward q).1 = q.1)
    (hY : ∀ i, Y i ⊆ X) (hC : S.Definable C)
    (T : DefinableFamilyTrivialization S Z (fun i => e.forward '' Y i) C) :
    DefinableFamilyTrivialization S X Y C := by
  let eC : DefinableHomeomorph S (restrictFamily X C) (restrictFamily Z C) :=
    e.restrict (fun _ h => h.2) (fun _ h => h.2)
      (definable_restrictFamily e.definable_source hC) (definable_restrictFamily e.definable_target hC)
      fun q hq => by
        change (e.forward q).1 ∈ C ∧ e.forward q ∈ Z ↔ q.1 ∈ C ∧ q ∈ X
        rw [hFirst q hq]
        simp only [e.maps_forward hq, hq, and_true]
  refine ⟨T.model, T.definable_model, T.modelParts, T.definable_modelParts, T.modelParts_subset,
    T.homeomorph.trans eC.symm, ?_, ?_⟩
  · intro q hq
    let z := T.homeomorph.forward q
    have hz : z ∈ Z := (T.homeomorph.maps_forward hq).2
    have hi : (e.inverse z).1 = z.1 := by
      have he := hFirst (e.inverse z) (e.maps_inverse hz)
      rw [e.invOn.2 hz] at he
      exact he.symm
    exact hi.trans (T.preserves_base q hq)
  · intro i q hq
    let z := T.homeomorph.forward q
    have hz : z ∈ Z := (T.homeomorph.maps_forward hq).2
    change e.inverse z ∈ Y i ↔ q.2 ∈ T.modelParts i
    rw [← T.compatible i q hq]
    constructor
    · intro hy
      exact ⟨e.inverse z, hy, e.invOn.2 hz⟩
    · rintro ⟨y, hy, he⟩
      change e.forward y = z at he
      rw [← he, e.invOn.1 (hY i hy)]
      exact hy

end DefinableFamilyTrivialization

variable {S : OMinStructure} {m n : ℕ}

private theorem definableClosure_product_family [DefinableRealField S] {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) : DefinableSetOf S.Definable (closure X) := by
  let e := Fin.appendHomeomorph (X := ℝ) m n
  have hEq : encodeSet (Rn m × Rn n) (closure X) = closure (encodeSet (Rn m × Rn n) X) := by
    change e.symm ⁻¹' closure X = closure (e.symm ⁻¹' X)
    exact e.symm.preimage_closure X
  change S.Definable (encodeSet _ _)
  rw [hEq]
  exact S.definableClosure hX

/-- A closed definable real family has a closed generic fiber in the order topology. -/
theorem DefinableType.isClosed_fiber_of_isClosed [DefinableRealField S] (p : DefinableType S m)
    {X : Set (Rn m × Rn n)} (hDef : DefinableSetOf S.Definable X) (hX : IsClosed X) :
    IsClosed (p.fiber X) := by
  apply closure_eq_iff_isClosed.mp
  change closure (DefinableGerm.genericFiber S p.toFilter X) = DefinableGerm.genericFiber S p.toFilter X
  rw [← DefinableGerm.genericFiber_fiberClosureFamily hDef]
  congr 1
  ext ⟨t, x⟩
  change x ∈ closure ((fun y : Rn n => (t, y)) ⁻¹' X) ↔ x ∈ (fun y : Rn n => (t, y)) ⁻¹' X
  have hC : Continuous (fun y : Rn n => (t, y)) := continuous_const.prodMk continuous_id
  rw [(hX.preimage hC).closure_eq]

/-- The extension of the closed unit cube is the corresponding order box. -/
theorem DefinableType.mem_extend_closedUnitCube_iff (p : DefinableType S m)
    (u : Fin n → p.GermField) : u ∈ p.extend (closedUnitCube n) ↔ ∀ i, u i ∈ Icc (-1) 1 := by
  open DefinableGerm in
  obtain ⟨f, hf, rfl⟩ := exists_vectorRep u
  change vectorOfFun (l := p.toFilter) f hf ∈ genericFiber S p.toFilter (univ ×ˢ closedUnitCube n) ↔ _
  rw [vectorOfFun_mem_genericFiber_iff]
  have hBound (x : Rn n) : x ∈ closedUnitCube n ↔ ∀ i, x i ∈ Icc (-1 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    simp only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le, mem_Icc]
  have hLower : S.DefinableMap (univ : Set (Rn m)) (fun _ => (-1 : ℝ)) := S.definable_const _ _ S.definable_univ
  have hUpper : S.DefinableMap (univ : Set (Rn m)) (fun _ => (1 : ℝ)) := S.definable_const _ _ S.definable_univ
  have hCoord (i : Fin n) :
      vectorOfFun (l := p.toFilter) f hf i ∈ Icc (-1) 1 ↔ ∀ᶠ t in p.toFilter, f t i ∈ Icc (-1 : ℝ) 1 := by
    change (ofFun (l := p.toFilter) _ hLower ≤ ofFun (fun t => f t i) (S.definableMap_coordinate hf i) ∧
      ofFun (fun t => f t i) (S.definableMap_coordinate hf i) ≤ ofFun _ hUpper) ↔ _
    rw [ofFun_le_iff, ofFun_le_iff]
    change ((∀ᶠ t in p.toFilter, -1 ≤ f t i) ∧ (∀ᶠ t in p.toFilter, f t i ≤ 1)) ↔
      ∀ᶠ t in p.toFilter, -1 ≤ f t i ∧ f t i ≤ 1
    exact eventually_and.symm
  simp only [mem_prod, mem_univ, true_and, hBound, hCoord, eventually_all]

/-- The generic triangulation hypothesis used in the proof of Hardt's theorem.
It concerns closed generic fibers inside the order unit cube and requires
compatibility with the listed subfamilies. -/
def OMinStructure.HasClosedBoundedGenericTriangulation (S : OMinStructure) (m n : ℕ) (ι : Type*) : Prop :=
  ∀ (p : DefinableType S m) (Z : Set (Rn m × Rn n)) (W : ι → Set (Rn m × Rn n)),
    DefinableSetOf S.Definable Z → (∀ i, DefinableSetOf S.Definable (W i)) → (∀ i, W i ⊆ Z) →
    IsClosed (p.fiber Z) → (∀ u ∈ p.fiber Z, ∀ i, u i ∈ Icc (-1) 1) →
    p.HasCompatibleGenericTriangulation Z W

/-- Coste, Theorem 5.22, reduced to triangulating closed bounded generic fibers.
The distinguished additional subfamily recovers the original, possibly
nonclosed and unbounded family after compactification. -/
theorem OMinStructure.exists_hardt_partition_of_generic_triangulation (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} {ι : Type*} [Finite ι]
    (hTri : S.HasClosedBoundedGenericTriangulation m n (Option ι))
    {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) := by
  let e := (DefinableHomeomorph.refl
    (show DefinableSetOf S.Definable (univ : Set (Rn m)) from S.definable_univ)).prod
      (S.compressionHomeomorph n)
  let X' := e.forward '' X
  have hAll : X ⊆ (univ : Set (Rn m)) ×ˢ (univ : Set (Rn n)) :=
    fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have hX' : DefinableSetOf S.Definable X' :=
    S.definable_image (S.definable_restrict hAll hX e.definable_forward)
  let eX : DefinableHomeomorph S X X' := e.restrict hAll
    (by rintro _ ⟨q, hq, rfl⟩; exact e.maps_forward (hAll hq)) hX hX' (fun q hq => by
      constructor
      · rintro ⟨w, hw, he⟩
        exact (e.bijOn.injOn (hAll hw) hq he) ▸ hw
      · exact mem_image_of_mem _)
  have hFirst (q : Rn m × Rn n) (hq : q ∈ X) : (eX.forward q).1 = q.1 := rfl
  let Z := closure X'
  let W : Option ι → Set (Rn m × Rn n) := fun j =>
    j.elim X' (fun i => eX.forward '' Y i)
  have hZDef : DefinableSetOf S.Definable Z := definableClosure_product_family hX'
  have hWDef (j : Option ι) : DefinableSetOf S.Definable (W j) := by
    cases j with
    | none => exact hX'
    | some i => exact S.definable_image (S.definable_restrict (hSub i) (hY i) eX.definable_forward)
  have hWSub (j : Option ι) : W j ⊆ Z := by
    cases j with
    | none => exact subset_closure
    | some i => exact (image_mono (hSub i)).trans subset_closure
  have hBound : Z ⊆ (univ : Set (Rn m)) ×ˢ closedUnitCube n := by
    apply closure_minimal _ (isClosed_univ.prod Metric.isClosed_closedBall)
    rintro z ⟨q, hq, rfl⟩
    have h := e.maps_forward (hAll hq)
    exact ⟨h.1, openUnitCube_subset_closedUnitCube n h.2⟩
  have hP (p : DefinableType S m) : p.HasCompatibleGenericTriangulation Z W := by
    apply hTri p Z W hZDef hWDef hWSub (p.isClosed_fiber_of_isClosed hZDef isClosed_closure)
    intro u hu
    exact (p.mem_extend_closedUnitCube_iff u).mp (DefinableGerm.genericFiber_mono hBound hu)
  obtain ⟨P, hPartition, hT⟩ := S.exists_trivialization_partition_of_generic_triangulation hZDef hWDef hP
  refine ⟨P, hPartition, ?_⟩
  intro C hC
  obtain ⟨T⟩ := hT C hC
  have hCDef := hPartition.definable C hC
  let T' := T.restrictToCompatiblePart hCDef (hWDef none) (hWSub none)
  exact ⟨T'.transportTarget eX hFirst hSub hCDef⟩

end LeanOMIN
