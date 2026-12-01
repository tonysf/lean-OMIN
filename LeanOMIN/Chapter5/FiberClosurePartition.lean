import LeanOMIN.Chapter3.FiberClosure
import LeanOMIN.Chapter3.DimensionValue
import LeanOMIN.Chapter2.DefinableCellCharts

/-!
# Closure on a partition of the parameter space

Coste, Lemma 5.17. Restrict a definable family to finitely many definable
pieces of its parameter space so that taking a fiber commutes with closure.
-/

open Set Function Topology

namespace LeanOMIN

variable {d m n : ℕ}

/-- The subfamily over a specified subset of the base. -/
def restrictBase (A : Set (Rn (m + n))) (B : Set (Rn m)) : Set (Rn (m + n)) :=
  A ∩ rawProdSet m n B univ

@[simp] theorem fin_append_mem_restrictBase {A : Set (Rn (m + n))} {B : Set (Rn m)}
    {x : Rn m} {y : Rn n} : Fin.append x y ∈ restrictBase A B ↔ Fin.append x y ∈ A ∧ x ∈ B := by
  simp [restrictBase, mem_rawProdSet]

theorem coordinateFiber_restrictBase {A : Set (Rn (m + n))} {B : Set (Rn m)}
    {x : Rn m} (hx : x ∈ B) : coordinateFiber x (restrictBase A B) = coordinateFiber x A := by
  ext y
  change Fin.append x y ∈ restrictBase A B ↔ Fin.append x y ∈ A
  simp [hx]

theorem OMinStructure.definable_restrictBase (S : OMinStructure) {A : Set (Rn (m + n))}
    {B : Set (Rn m)} (hA : S.Definable A) (hB : S.Definable B) : S.Definable (restrictBase A B) :=
  S.definable_inter hA (S.definable_prod hB S.definable_univ)

/-- After restricting the family to this base, closure and taking a fiber commute there. -/
def FiberClosureAgrees (A : Set (Rn (m + n))) (B : Set (Rn m)) : Prop :=
  ∀ x ∈ B, coordinateFiber x (closure (restrictBase A B)) = closure (coordinateFiber x A)

theorem FiberClosureAgrees.mono {A : Set (Rn (m + n))} {B C : Set (Rn m)}
    (hC : FiberClosureAgrees A C) (hBC : B ⊆ C) : FiberClosureAgrees A B := by
  intro x hx
  have hSub : restrictBase A B ⊆ restrictBase A C := by
    intro z hz
    obtain ⟨⟨u, v⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    simp only [splitAtEquiv_symm_apply, fin_append_mem_restrictBase] at hz ⊢
    exact ⟨hz.1, hBC hz.2⟩
  refine Subset.antisymm ?_ ?_
  · intro y hy
    rw [← hC x (hBC hx)]
    exact closure_mono hSub hy
  · rw [← coordinateFiber_restrictBase hx]
    exact closure_coordinateFiber_subset _ _

private theorem fiberClosureAgrees_of_disjoint_discrepancy {A : Set (Rn (m + n))}
    {C : Set (Rn m)} (h : Disjoint C (fiberClosureDiscrepancy A)) : FiberClosureAgrees A C := by
  intro x hx
  have hEq : coordinateFiber x (closure A) = closure (coordinateFiber x A) :=
    not_ne_iff.mp (disjoint_left.mp h hx)
  refine Subset.antisymm ?_ ?_
  · intro y hy
    rw [← hEq]
    exact closure_mono inter_subset_left hy
  · rw [← coordinateFiber_restrictBase hx]
    exact closure_coordinateFiber_subset _ _

private def baseFiberMap (f : Rn d → Rn m) (n : ℕ) (z : Rn (d + n)) : Rn (m + n) :=
  Fin.append (f (splitAtEquiv d n z).1) (splitAtEquiv d n z).2

@[simp] private theorem baseFiberMap_fin_append (f : Rn d → Rn m) (x : Rn d) (y : Rn n) :
    baseFiberMap f n (Fin.append x y) = Fin.append (f x) y := by
  simp [baseFiberMap]

private theorem isEmbedding_baseFiberMap {f : Rn d → Rn m} (hf : IsEmbedding f) :
    IsEmbedding (baseFiberMap f n) := by
  let E := Fin.appendHomeomorph (X := ℝ) m n
  let F := Fin.appendHomeomorph (X := ℝ) d n
  have he : baseFiberMap f n = E ∘ Prod.map f id ∘ F.symm := by
    funext z
    rfl
  rw [he]
  exact E.isEmbedding.comp ((hf.prodMap IsEmbedding.id).comp F.symm.isEmbedding)

private theorem definableMap_baseFiberMap (S : OMinStructure) {f : Rn d → Rn m}
    (hf : S.DefinableMap univ f) : S.DefinableMap univ (baseFiberMap f n) := by
  let F (z : Rn (d + n)) := (splitAtEquiv d n z).1
  let G (z : Rn (d + n)) := (splitAtEquiv d n z).2
  have hF : S.DefinableMap univ F :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ
  have hG : S.DefinableMap univ G :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb d) S.definable_univ
  exact definableMap_append (S.definable_comp hF hf (mapsTo_univ _ _)) hG

private theorem coordinateFiber_preimage_baseFiberMap (f : Rn d → Rn m)
    (A : Set (Rn (m + n))) (x : Rn d) :
    coordinateFiber x ((baseFiberMap f n) ⁻¹' A) = coordinateFiber (f x) A := by
  ext y
  change baseFiberMap f n (Fin.append x y) ∈ A ↔ Fin.append (f x) y ∈ A
  rw [baseFiberMap_fin_append]

private theorem image_restrictBase_preimage (f : Rn d → Rn m)
    (A : Set (Rn (m + n))) (B : Set (Rn d)) :
    baseFiberMap f n '' restrictBase ((baseFiberMap f n) ⁻¹' A) B = restrictBase A (f '' B) := by
  ext z
  obtain ⟨⟨u, v⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
  rw [splitAtEquiv_symm_apply, fin_append_mem_restrictBase]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv d n).symm.surjective z
    rw [splitAtEquiv_symm_apply, baseFiberMap_fin_append] at he
    rw [splitAtEquiv_symm_apply, fin_append_mem_restrictBase, mem_preimage,
      baseFiberMap_fin_append] at hz
    have hf : f x = u := by
      simpa only [splitAtEquiv_fin_append] using congrArg (fun w => (splitAtEquiv m n w).1) he
    exact ⟨he ▸ hz.1, ⟨x, hz.2, hf⟩⟩
  · rintro ⟨hz, x, hx, rfl⟩
    refine ⟨Fin.append x v, ?_, baseFiberMap_fin_append f x v⟩
    simpa only [fin_append_mem_restrictBase, mem_preimage, baseFiberMap_fin_append] using And.intro hz hx

private theorem FiberClosureAgrees.image_of_embedding {f : Rn d → Rn m} (hf : IsEmbedding f)
    {A : Set (Rn (m + n))} {B : Set (Rn d)}
    (h : FiberClosureAgrees ((baseFiberMap f n) ⁻¹' A) B) : FiberClosureAgrees A (f '' B) := by
  rintro _ ⟨x, hx, rfl⟩
  have he := (isEmbedding_baseFiberMap (n := n) hf).closure_eq_preimage_closure_image
    (restrictBase ((baseFiberMap f n) ⁻¹' A) B)
  rw [image_restrictBase_preimage] at he
  have hxEq := h x hx
  rw [he, coordinateFiber_preimage_baseFiberMap, coordinateFiber_preimage_baseFiberMap] at hxEq
  exact hxEq

/-- Data of a finite definable partition of a base set on which closure commutes with fibers. -/
structure IsFiberClosurePartition (S : OMinStructure) (A : Set (Rn (m + n)))
    (D : Set (Rn m)) (P : Set (Set (Rn m))) : Prop where
  finite : P.Finite
  pairwiseDisjoint : P.PairwiseDisjoint id
  cover : ⋃₀ P = D
  definable : ∀ B ∈ P, S.Definable B
  nonempty : ∀ B ∈ P, B.Nonempty
  agrees : ∀ B ∈ P, FiberClosureAgrees A B

namespace IsFiberClosurePartition

variable {S : OMinStructure} {A : Set (Rn (m + n))} {D : Set (Rn m)} {P : Set (Set (Rn m))}

theorem subset (hP : IsFiberClosurePartition S A D P) {B : Set (Rn m)} (hB : B ∈ P) : B ⊆ D :=
  fun _ hx => hP.cover ▸ mem_sUnion_of_mem hx hB

private theorem image_of_embedding {f : Rn d → Rn m} (hf : IsEmbedding f)
    (hfDef : S.DefinableMap univ f) {B : Set (Rn d)} {Q : Set (Set (Rn d))}
    (hQ : IsFiberClosurePartition S ((baseFiberMap f n) ⁻¹' A) B Q) :
    IsFiberClosurePartition S A (f '' B) ((fun C => f '' C) '' Q) := by
  refine ⟨hQ.finite.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨E, hE, rfl⟩ hNe
    have hDis := hQ.pairwiseDisjoint hC hE (fun he => hNe (congrArg (fun T => f '' T) he))
    exact disjoint_image_of_injective hf.injective hDis
  · ext x
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, ⟨y, hy, rfl⟩⟩
      exact ⟨y, hQ.subset hC hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← hQ.cover] at hy
      obtain ⟨C, hC, hyC⟩ := mem_sUnion.mp hy
      exact ⟨f '' C, mem_image_of_mem _ hC, mem_image_of_mem _ hyC⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact S.definable_image (S.definable_restrict (B := C) (subset_univ _) (hQ.definable C hC) hfDef)
  · rintro _ ⟨C, hC, rfl⟩
    exact (hQ.nonempty C hC).image _
  · rintro _ ⟨C, hC, rfl⟩
    exact (hQ.agrees C hC).image_of_embedding hf

end IsFiberClosurePartition

/-- Coste, Lemma 5.17. A definable family has a finite definable partition of
its base so that closure commutes with every fiber of each restricted family. -/
theorem OMinStructure.exists_fiberClosurePartition (S : OMinStructure) [DefinableRealField S]
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ P : Set (Set (Rn m)), IsFiberClosurePartition S A univ P := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let Bad := fiberClosureDiscrepancy A
    have hBad : S.Definable Bad := S.definableFiberClosureDiscrepancy hA
    have hBadDim : S.dim Bad < (m : WithBot ℕ) := S.dim_fiberClosureDiscrepancy_lt hA
    obtain ⟨D, hAdapt, hCells⟩ :=
      (S.hasSharedPrefixCellDecomposition m).toRecursive [Bad] (by simpa using hBad)
    have hEach (i : Fin D.cells.length) :
        ∃ Q : Set (Set (Rn m)), IsFiberClosurePartition S A (D.cells.get i).carrier Q := by
      let c := D.cells.get i
      have hc : c ∈ D.cells := List.get_mem _ _
      have hCyl := hCells c hc
      rcases hAdapt Bad (by simp) c hc with hSub | hDisj
      · have hDim : c.shape.dim < m :=
          WithBot.coe_lt_coe.mp (hCyl.dim_eq.symm.trans_lt ((S.dim_mono hSub).trans_lt hBadDim))
        obtain ⟨e, he⟩ := hCyl.exists_definableHomeomorph
        let f : Rn c.shape.dim → Rn m := fun x => (e x).val
        have hEmb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
        have hPreimage : S.Definable ((baseFiberMap f n) ⁻¹' A) := by
          simpa only [mem_univ, true_and, setOf_mem_eq] using
            S.definable_preimageOn (definableMap_baseFiberMap (n := n) S he) hA
        obtain ⟨Q, hQ⟩ := ih c.shape.dim hDim hPreimage
        have hImage : f '' univ = c.carrier := by
          ext x
          constructor
          · rintro ⟨y, _, rfl⟩
            exact (e y).property
          · intro hx
            exact ⟨e.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
        exact ⟨_, hImage ▸ hQ.image_of_embedding hEmb he⟩
      · refine ⟨{c.carrier}, finite_singleton _, pairwiseDisjoint_singleton _ _, sUnion_singleton _, ?_, ?_, ?_⟩
        · rintro _ rfl
          exact c.definable
        · rintro _ rfl
          exact ⟨c.homeomorph.symm 0, (c.homeomorph.symm 0).property⟩
        · rintro _ rfl
          exact fiberClosureAgrees_of_disjoint_discrepancy hDisj
    choose Q hQ using hEach
    refine ⟨⋃ i, Q i, finite_iUnion (fun i => (hQ i).finite), ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB C hC hNe
      obtain ⟨i, hi⟩ := mem_iUnion.mp hB
      obtain ⟨j, hj⟩ := mem_iUnion.mp hC
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (D.disjoint.rel_get_of_lt hij).mono ((hQ i).subset hi) ((hQ j).subset hj)
      · exact (hQ i).pairwiseDisjoint hi hj hNe
      · exact (D.disjoint.rel_get_of_lt hji).symm.mono ((hQ i).subset hi) ((hQ j).subset hj)
    · ext x
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      obtain ⟨c, hc, hx⟩ := D.cover x
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
      rw [← (hQ i).cover] at hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      exact mem_sUnion_of_mem hxB (mem_iUnion.mpr ⟨i, hB⟩)
    · intro B hB
      obtain ⟨i, hi⟩ := mem_iUnion.mp hB
      exact (hQ i).definable B hi
    · intro B hB
      obtain ⟨i, hi⟩ := mem_iUnion.mp hB
      exact (hQ i).nonempty B hi
    · intro B hB
      obtain ⟨i, hi⟩ := mem_iUnion.mp hB
      exact (hQ i).agrees B hi

end LeanOMIN
