import LeanOMIN.Chapter5.FiberGlobalClosure
import LeanOMIN.Chapter5.UnitCubeCoordinates
import Mathlib.Topology.Maps.Proper.Basic

/-!
# From fiberwise to piecewise continuity

Coste, Exercise 5.21. A definable family of continuous maps is globally
continuous after restricting to finitely many definable pieces of the base.
-/

open Set Function Topology Filter

namespace LeanOMIN

private theorem continuous_of_isClosed_graph_compact_range {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {K : Set β}
    (hK : IsCompact K) (hMaps : ∀ x, f x ∈ K) (hGraph : IsClosed {p : α × β | p.2 = f p.1}) :
    Continuous f := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [continuous_iff_isClosed]
  intro C hC
  let P (p : α × K) : α × β := (p.1, p.2.val)
  have hP : Continuous P := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let U : Set (α × K) := P ⁻¹' {p : α × β | p.2 = f p.1} ∩ (fun p : α × K => p.2.val) ⁻¹' C
  have hU : IsClosed U := (hGraph.preimage hP).inter (hC.preimage hP.snd)
  have hEq : Prod.fst '' U = f ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨⟨z, y⟩, ⟨hy, hMem⟩, rfl⟩
      change f z ∈ C
      exact (show y.val = f z from hy) ▸ hMem
    · intro hx
      exact ⟨(x, ⟨f x, hMaps x⟩), ⟨rfl, hx⟩, rfl⟩
  rw [← hEq]
  exact isClosedMap_fst_of_compactSpace U hU

private theorem continuousOn_compressVector_iff {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : α → Rn k} {D : Set α} : ContinuousOn (compressRn ∘ f) D ↔ ContinuousOn f D := by
  rw [continuousOn_iff_continuous_restrict, continuousOn_iff_continuous_restrict]
  exact ((isEmbedding_compressRn k).continuous_iff (f := D.restrict f)).symm

private def assocCoordinates (m n k : ℕ) : Fin ((m + n) + k) ≃ Fin (m + (n + k)) :=
  finCongr (Nat.add_assoc m n k)

private theorem assocCoordinates_symm_fin_append {m n k : ℕ} (t : Rn m) (x : Rn n) (y : Rn k) :
    (reindexRn (assocCoordinates m n k)).symm (Fin.append t (Fin.append x y)) = Fin.append (Fin.append t x) y := by
  rw [Fin.append_assoc]
  rfl

private def fiberGraph {m n k : ℕ} (A : Set (Rn (m + n))) (f : Rn (m + n) → Rn k) :
    Set (Rn (m + (n + k))) :=
  reindexSet (assocCoordinates m n k) (graphCell A f)

@[simp] private theorem mem_fiberGraph {m n k : ℕ} {A : Set (Rn (m + n))} {f : Rn (m + n) → Rn k}
    {t : Rn m} {x : Rn n} {y : Rn k} : Fin.append t (Fin.append x y) ∈ fiberGraph A f ↔
      Fin.append t x ∈ A ∧ y = f (Fin.append t x) := by
  rw [fiberGraph, mem_reindexSet, assocCoordinates_symm_fin_append, fin_append_mem_graphCell]

private def fiberGraphAmbient {m n : ℕ} (A : Set (Rn (m + n))) (k : ℕ) : Set (Rn (m + (n + k))) :=
  reindexSet (assocCoordinates m n k) (rawProdSet (m + n) k A univ)

@[simp] private theorem mem_fiberGraphAmbient {m n k : ℕ} {A : Set (Rn (m + n))}
    {t : Rn m} {x : Rn n} {y : Rn k} : Fin.append t (Fin.append x y) ∈ fiberGraphAmbient A k ↔
      Fin.append t x ∈ A := by
  rw [fiberGraphAmbient, mem_reindexSet, assocCoordinates_symm_fin_append]
  simp [mem_rawProdSet]

private theorem fiberGraph_subset_fiberGraphAmbient {m n k : ℕ} {A : Set (Rn (m + n))} {f : Rn (m + n) → Rn k} :
    fiberGraph A f ⊆ fiberGraphAmbient A k := by
  intro z hz
  obtain ⟨⟨t, w⟩, rfl⟩ := (splitAtEquiv m (n + k)).symm.surjective z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv n k).symm.surjective w
  simp only [splitAtEquiv_symm_apply, mem_fiberGraphAmbient, mem_fiberGraph] at hz ⊢
  exact hz.1

private theorem isClosed_coordinateFiber_fiberGraph {m n k : ℕ} {A : Set (Rn (m + n))}
    {f : Rn (m + n) → Rn k} (t : Rn m)
    (h : ContinuousOn (fun x : Rn n => f (Fin.append t x)) (coordinateFiber t A)) :
    IsClosed ((Subtype.val : coordinateFiber t (fiberGraphAmbient A k) → Rn (n + k)) ⁻¹'
      coordinateFiber t (fiberGraph A f)) := by
  let e := Fin.appendHomeomorph (X := ℝ) n k
  let V := coordinateFiber t (fiberGraphAmbient A k)
  have hAppend (z : V) : z.val = Fin.append (e.symm z.val).1 (e.symm z.val).2 :=
    (e.apply_symm_apply z.val).symm
  have hXMem (z : V) : (e.symm z.val).1 ∈ coordinateFiber t A := by
    have hz := z.property
    change Fin.append t z.val ∈ fiberGraphAmbient A k at hz
    rw [hAppend z, mem_fiberGraphAmbient] at hz
    exact hz
  let x (z : V) : coordinateFiber t A := ⟨(e.symm z.val).1, hXMem z⟩
  let y (z : V) : Rn k := (e.symm z.val).2
  have hx : Continuous x := (e.symm.continuous.fst.comp continuous_subtype_val).subtype_mk _
  have hy : Continuous y := e.symm.continuous.snd.comp continuous_subtype_val
  rw [continuousOn_iff_continuous_restrict] at h
  have hEq : (Subtype.val : V → Rn (n + k)) ⁻¹' coordinateFiber t (fiberGraph A f) =
      {z : V | y z = f (Fin.append t (x z).val)} := by
    ext z
    change Fin.append t z.val ∈ fiberGraph A f ↔ (e.symm z.val).2 = f (Fin.append t (e.symm z.val).1)
    calc
      _ ↔ Fin.append t (Fin.append (e.symm z.val).1 (e.symm z.val).2) ∈ fiberGraph A f := by
        rw [← hAppend z]
      _ ↔ _ := mem_fiberGraph.trans (and_iff_right (hXMem z))
  rw [hEq]
  exact isClosed_eq hy (h.comp hx)

private theorem isClosed_graph_restrictBase_of_isClosed_fiberGraph {m n k : ℕ}
    {A : Set (Rn (m + n))} {f : Rn (m + n) → Rn k} {C : Set (Rn m)}
    (h : IsClosed
      ((Subtype.val : restrictBase (fiberGraphAmbient A k) C → Rn (m + (n + k))) ⁻¹'
        restrictBase (fiberGraph A f) C)) :
    IsClosed {z : restrictBase A C × Rn k | z.2 = f z.1.val} := by
  let D := restrictBase A C
  let E := restrictBase (fiberGraphAmbient A k) C
  let e := Fin.appendHomeomorph (X := ℝ) m n
  let t (x : D) := (e.symm x.val).1
  let u (x : D) := (e.symm x.val).2
  have hAppend (x : D) : Fin.append (t x) (u x) = x.val := e.apply_symm_apply x.val
  have hBase (x : D) : t x ∈ C := (mem_rawProdSet.mp x.property.2).1
  let q (z : D × Rn k) := Fin.append (t z.1) (Fin.append (u z.1) z.2)
  have hqMem (z : D × Rn k) : q z ∈ E := by
    change Fin.append (t z.1) (Fin.append (u z.1) z.2) ∈ restrictBase (fiberGraphAmbient A k) C
    rw [fin_append_mem_restrictBase, mem_fiberGraphAmbient, hAppend]
    exact ⟨z.1.property.1, hBase z.1⟩
  let g (z : D × Rn k) : E := ⟨q z, hqMem z⟩
  have ht : Continuous t := e.symm.continuous.fst.comp continuous_subtype_val
  have hu : Continuous u := e.symm.continuous.snd.comp continuous_subtype_val
  have hq : Continuous q := (Fin.appendHomeomorph (X := ℝ) m (n + k)).continuous.comp
    ((ht.comp continuous_fst).prodMk ((Fin.appendHomeomorph (X := ℝ) n k).continuous.comp
      ((hu.comp continuous_fst).prodMk continuous_snd)))
  have hg : Continuous g := hq.subtype_mk _
  have hEq : g ⁻¹' ((Subtype.val : E → Rn (m + (n + k))) ⁻¹' restrictBase (fiberGraph A f) C) =
      {z : D × Rn k | z.2 = f z.1.val} := by
    ext z
    change Fin.append (t z.1) (Fin.append (u z.1) z.2) ∈ restrictBase (fiberGraph A f) C ↔
      z.2 = f z.1.val
    rw [fin_append_mem_restrictBase, mem_fiberGraph, hAppend]
    simp only [z.1.property.1, hBase, true_and, and_true]
  rw [← hEq]
  exact h.preimage hg

/-- Coste, Exercise 5.21. A definable map which is continuous on each fiber
is continuous on the restriction over each piece of a finite definable partition. -/
theorem OMinStructure.exists_continuous_restrictBase_partition (S : OMinStructure) [DefinableRealField S]
    {m n k : ℕ} {A : Set (Rn (m + n))} {f : Rn (m + n) → Rn k}
    (hf : S.DefinableMap A f)
    (hFiber : ∀ t : Rn m, ContinuousOn (fun x : Rn n => f (Fin.append t x)) (coordinateFiber t A)) :
    ∃ P : Set (Set (Rn m)), P.Finite ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = univ ∧
      ∀ C ∈ P, S.Definable C ∧ C.Nonempty ∧ ContinuousOn f (restrictBase A C) := by
  let g := compressRn ∘ f
  have hg : S.DefinableMap A g := S.definable_comp hf (S.definable_compressRn k) (mapsTo_univ _ _)
  have hGraph : S.Definable (fiberGraph A g) :=
    S.definable_reindex (assocCoordinates m n k) (S.definableGraphCell hg)
  have hFiberG (t : Rn m) : ContinuousOn (fun x : Rn n => g (Fin.append t x)) (coordinateFiber t A) :=
    continuousOn_compressVector_iff.mpr (hFiber t)
  obtain ⟨P, hP⟩ := S.exists_fiberClosurePartition hGraph
  refine ⟨P, hP.finite, hP.pairwiseDisjoint, hP.cover, ?_⟩
  intro C hC
  refine ⟨hP.definable C hC, hP.nonempty C hC, continuousOn_compressVector_iff.mp ?_⟩
  have hClosed := (hP.agrees C hC).isClosed_restrictBase fiberGraph_subset_fiberGraphAmbient
    (fun t _ => isClosed_coordinateFiber_fiberGraph t (hFiberG t))
  have hGraphClosed := isClosed_graph_restrictBase_of_isClosed_fiberGraph hClosed
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_of_isClosed_graph_compact_range (isCompact_closedBall (0 : Rn k) 1)
    (fun x => openUnitCube_subset_closedUnitCube k (mapsTo_compressRn k (mem_univ (f x.val)))) hGraphClosed

/-- Fiberwise continuity on a large set of parameters is equivalent to global
continuity after restricting to a possibly smaller large set. -/
theorem DefinableType.eventually_continuous_coordinateFiber_iff_exists_large_continuousOn_restrictBase
    {S : OMinStructure} [DefinableRealField S] {m n k : ℕ} (p : DefinableType S m)
    {A : Set (Rn (m + n))} (hA : S.Definable A) {f : Rn (m + n) → Rn k} (hf : S.DefinableMap A f) :
    (∀ᶠ t in p.toFilter, ContinuousOn (fun x : Rn n => f (Fin.append t x)) (coordinateFiber t A)) ↔
      ∃ C, p.large C ∧ ContinuousOn f (restrictBase A C) := by
  constructor
  · intro h
    obtain ⟨E, hE, hEvery⟩ := p.mem_toFilter_iff.mp h
    have hfE : S.DefinableMap (restrictBase A E) f :=
      S.definable_restrict inter_subset_left (S.definable_restrictBase hA (p.large_definable hE)) hf
    have hFiber (t : Rn m) :
        ContinuousOn (fun x : Rn n => f (Fin.append t x)) (coordinateFiber t (restrictBase A E)) := by
      by_cases ht : t ∈ E
      · rw [coordinateFiber_restrictBase ht]
        exact hEvery ht
      · have he : coordinateFiber t (restrictBase A E) = ∅ := by
          ext y
          change Fin.append t y ∈ restrictBase A E ↔ y ∈ (∅ : Set (Rn n))
          simp only [fin_append_mem_restrictBase, ht, and_false, mem_empty_iff_false]
        rw [he]
        exact continuousOn_empty _
    obtain ⟨P, hFinite, _, hCover, hPieces⟩ := S.exists_continuous_restrictBase_partition hfE hFiber
    obtain ⟨C, hCP, hC⟩ := p.exists_large_of_finite_cover hFinite hCover (fun D hDP => (hPieces D hDP).1)
    refine ⟨C ∩ E, p.large_inter hC hE, (hPieces C hCP).2.2.mono ?_⟩
    intro z hz
    obtain ⟨⟨t, x⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    simp only [splitAtEquiv_symm_apply, fin_append_mem_restrictBase, mem_inter_iff] at hz ⊢
    exact ⟨⟨hz.1, hz.2.2⟩, hz.2.1⟩
  · rintro ⟨C, hC, hCont⟩
    have hMem := (p.mem_toFilter_iff_of_definable (p.large_definable hC)).mpr hC
    filter_upwards [hMem] with t ht
    have hAppend : Continuous (Fin.append t : Rn n → Rn (m + n)) :=
      (Fin.appendHomeomorph (X := ℝ) m n).continuous.comp (continuous_const.prodMk continuous_id)
    exact hCont.comp hAppend.continuousOn (fun _ hx => fin_append_mem_restrictBase.mpr ⟨hx, ht⟩)

end LeanOMIN
