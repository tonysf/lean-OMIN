import LeanOMIN.Chapter5.CompressedFamilyGraph
import LeanOMIN.Chapter5.FamilyFiberHomeomorph
import LeanOMIN.Chapter5.FunctionRangeNormalization

open Set Function

namespace LeanOMIN

/-- The projected case of function triviality on closed families whose
fibers lie in the closed unit cube. -/
def OMinStructure.HasClosedBoundedProjectedTrivializations (S : OMinStructure) (m n : ℕ)
    (ι : Type*) : Prop :=
  ∀ (Z : Set (Rn m × Rn (1 + n))) (hZ : DefinableSetOf S.Definable Z)
    (W : ι → Set (Rn m × Rn (1 + n))),
    (∀ i, DefinableSetOf S.Definable (W i)) → (∀ i, W i ⊆ Z) →
    IsClosed Z → (∀ q ∈ Z, q.2 ∈ closedUnitCube (1 + n)) →
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap hZ) W C)

private theorem definableClosure_product_family {S : OMinStructure} {m n : ℕ} {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) : DefinableSetOf S.Definable (closure X) := by
  let e := Fin.appendHomeomorph (X := ℝ) m n
  have he : encodeSet (Rn m × Rn n) (closure X) = closure (encodeSet (Rn m × Rn n) X) := by
    change e.symm ⁻¹' closure X = closure (e.symm ⁻¹' X)
    exact e.symm.preimage_closure X
  change S.Definable (encodeSet _ _)
  rw [he]
  exact S.definableClosure hX

private def boundaryValue (b : Bool) : Rn 1 := scalarToRn1 (if b then 1 else -1)

private def boundaryPoint (n : ℕ) (b : Bool) : Rn (1 + n) := Fin.append (boundaryValue b) 0

private def boundaryTrack (m n : ℕ) (b : Bool) : Set (Rn m × Rn (1 + n)) := univ ×ˢ {boundaryPoint n b}

private theorem boundaryPoint_mem_cube (n : ℕ) (b : Bool) : boundaryPoint n b ∈ closedUnitCube (1 + n) := by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · change dist (Fin.append (boundaryValue b) (0 : Rn n) (Fin.castAdd n i)) 0 ≤ 1
    cases b <;> simp [boundaryValue, scalarToRn1]
  · change dist (Fin.append (boundaryValue b) (0 : Rn n) (Fin.natAdd 1 i)) 0 ≤ 1
    simp

/-- The compactification step in Coste, Theorem 5.24. A closed bounded
projected trivialization, compatible with the compressed graph and the
two endpoint tracks, transfers to the original continuous family. -/
theorem OMinStructure.exists_functionTrivialization_partition_of_closedBounded_projection (S : OMinStructure)
    {m n : ℕ} {ι : Type*} (hProj : S.HasClosedBoundedProjectedTrivializations m n (Option (ι ⊕ Bool)))
    {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hf : ContinuousOn f.toFun X) (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) := by
  let e := f.compressedGraphHomeomorph hf
  let G := f.compressedGraphMap '' X
  let Z := closure G ∪ (boundaryTrack m n false ∪ boundaryTrack m n true)
  let W : Option (ι ⊕ Bool) → Set (Rn m × Rn (1 + n))
    | none => G
    | some (.inl i) => e.forward '' Y i
    | some (.inr b) => boundaryTrack m n b
  have hG : DefinableSetOf S.Definable G := e.definable_target
  have hTrack (b : Bool) : DefinableSetOf S.Definable (boundaryTrack m n b) :=
    S.definable_prod S.definable_univ (S.definable_singleton (boundaryPoint n b))
  have hZ : DefinableSetOf S.Definable Z := S.definable_union (definableClosure_product_family hG)
    (S.definable_union (hTrack false) (hTrack true))
  have hWG : G ⊆ Z := subset_closure.trans subset_union_left
  have hW (i) : DefinableSetOf S.Definable (W i) := by
    rcases i with _ | (i | b)
    · exact hG
    · exact S.definable_image (S.definable_restrict (hSub i) (hY i) e.definable_forward)
    · exact hTrack b
  have hWSub (i) : W i ⊆ Z := by
    rcases i with _ | (i | b)
    · exact hWG
    · exact (image_mono (hSub i)).trans hWG
    · cases b
      · exact subset_union_left.trans subset_union_right
      · exact subset_union_right.trans subset_union_right
  have hTrackClosed (b : Bool) : IsClosed (boundaryTrack m n b) := isClosed_univ.prod isClosed_singleton
  have hClosed : IsClosed Z := isClosed_closure.union ((hTrackClosed false).union (hTrackClosed true))
  have hBound : ∀ q ∈ Z, q.2 ∈ closedUnitCube (1 + n) := by
    have hGsub : G ⊆ Prod.snd ⁻¹' closedUnitCube (1 + n) := by
      rintro _ ⟨p, hp, rfl⟩
      exact openUnitCube_subset_closedUnitCube _ (f.compressedGraphMap_mem_openUnitCube p)
    have hGcl := closure_minimal hGsub
      ((Metric.isClosed_closedBall (x := (0 : Rn (1 + n))) (ε := 1)).preimage continuous_snd)
    rintro q (hq | hq | hq)
    · exact hGcl hq
    · exact hq.2.symm ▸ boundaryPoint_mem_cube n false
    · exact hq.2.symm ▸ boundaryPoint_mem_cube n true
  obtain ⟨P, hP, hTriv⟩ := hProj Z hZ W hW hWSub hClosed hBound
  refine ⟨P, hP, fun C hC => ?_⟩
  obtain ⟨T⟩ := hTriv C hC
  obtain ⟨t₀, ht₀⟩ := hP.nonempty C hC
  let hDef := hP.definable C hC
  let N := T.normalizeRangeAt hDef ht₀
  have hFixed (b : Bool) : ∀ t ∈ C,
      N.rangeHomeomorph.forward (t, boundaryValue b) = (t, boundaryValue b) := by
    apply T.normalizeRangeAt_fixed_of_part hDef ht₀ (some (.inr b)) (boundaryValue b)
    · intro q hq
      have he : q.2 = boundaryPoint n b := hq.2
      change (splitAtEquiv 1 n q.2).1 = _
      rw [he, boundaryPoint, ← splitAtEquiv_symm_apply, Equiv.apply_symm_apply]
    · have hq : (t₀, boundaryPoint n b) ∈ W (some (.inr b)) := ⟨mem_univ _, rfl⟩
      exact ⟨boundaryPoint n b, hWSub (some (Sum.inr b)) hq, hq⟩
  let unitRange := N.rangeOnUnitCube hDef (hFixed false) (hFixed true)
  let Tg := N.domain.restrictToCompatiblePart hDef hG hWG
  let Tgraph : DefinableFamilyTrivialization S G (fun i => e.forward '' Y i) C := {
    model := Tg.model
    definable_model := Tg.definable_model
    modelParts i := Tg.modelParts (.inl i)
    definable_modelParts i := Tg.definable_modelParts (.inl i)
    modelParts_subset i := Tg.modelParts_subset (.inl i)
    homeomorph := Tg.homeomorph
    preserves_base := Tg.preserves_base
    compatible i := Tg.compatible (.inl i) }
  let eC : DefinableHomeomorph S (restrictFamily X C) (restrictFamily G C) :=
    e.restrict (fun _ h => h.2) (fun _ h => h.2) (definable_restrictFamily f.definable_domain hDef)
      (definable_restrictFamily hG hDef) (fun q hq => by
        change q.1 ∈ C ∧ e.forward q ∈ G ↔ q.1 ∈ C ∧ q ∈ X
        exact and_congr_right (fun _ => iff_of_true (e.maps_forward hq) hq))
  let eModel := (e.fiberOfBasePreserving (fun _ _ => rfl) t₀).trans (Tgraph.fiberHomeomorph ht₀).symm
  let A := familyFiber X t₀
  let idC := DefinableHomeomorph.refl (show DefinableSetOf S.Definable C from hDef)
  let domainHomeomorph := ((idC.prod eModel).trans Tgraph.homeomorph).trans eC.symm
  let parts (i : ι) := {x ∈ A | eModel.forward x ∈ Tgraph.modelParts i}
  let domain : DefinableFamilyTrivialization S X Y C := {
    model := A
    definable_model := eModel.definable_source
    modelParts := parts
    definable_modelParts i := S.definable_preimageOn eModel.definable_forward (Tgraph.definable_modelParts i)
    modelParts_subset _ := fun _ h => h.1
    homeomorph := domainHomeomorph
    preserves_base := by
      intro q hq
      let w := (q.1, eModel.forward q.2)
      have hw : w ∈ C ×ˢ Tgraph.model := ⟨hq.1, eModel.maps_forward hq.2⟩
      exact Tgraph.preserves_base w hw
    compatible := by
      intro i q hq
      let w := (q.1, eModel.forward q.2)
      have hw : w ∈ C ×ˢ Tgraph.model := ⟨hq.1, eModel.maps_forward hq.2⟩
      let z := Tgraph.homeomorph.forward w
      have hz : z ∈ G := (Tgraph.homeomorph.maps_forward hw).2
      have h := Tgraph.compatible i w hw
      change (e.inverse z ∈ Y i) ↔ q.2 ∈ parts i
      change z ∈ e.forward '' Y i ↔ eModel.forward q.2 ∈ Tgraph.modelParts i at h
      change (e.inverse z ∈ Y i) ↔ q.2 ∈ A ∧ eModel.forward q.2 ∈ Tgraph.modelParts i
      have hImage : e.inverse z ∈ Y i ↔ z ∈ e.forward '' Y i := by
        constructor
        · intro hzY
          exact ⟨e.inverse z, hzY, e.invOn.2 hz⟩
        · rintro ⟨y, hy, he⟩
          rw [← he, e.invOn.1 (hSub i hy)]
          exact hy
      exact hImage.trans (h.trans (and_iff_right hq.2).symm) }
  let c := S.compressionHomeomorph 1
  let cC := idC.prod c
  let L := (cC.trans unitRange).trans cC.symm
  have hModel : MapsTo N.modelFunction Tgraph.model (openUnitCube 1) := by
    intro x hx
    have hm : (t₀, x) ∈ C ×ˢ N.domain.model := ⟨ht₀, N.domain.modelParts_subset none hx⟩
    have hg : N.domain.homeomorph.forward (t₀, x) ∈ G :=
      (N.domain.compatible none (t₀, x) hm).mpr hx
    have he := N.commutes (t₀, x) hm
    rw [T.normalizeRangeAt_range_forward_at_ref hDef ht₀] at he
    obtain ⟨p, hp, heq⟩ := hg
    rw [← heq] at he
    change (splitAtEquiv 1 n (f.compressedGraphMap p).2).1 = N.modelFunction x at he
    rw [← he, f.firstCoordinate_compressedGraphMap]
    exact c.maps_forward (mem_univ _)
  refine ⟨{
    domain := domain
    modelFunction := c.inverse ∘ N.modelFunction ∘ eModel.forward
    definable_modelFunction := S.definable_comp
      (S.definable_comp eModel.definable_forward
        (S.definable_restrict (N.domain.modelParts_subset none) Tgraph.definable_model N.definable_modelFunction)
        eModel.maps_forward)
      c.definable_inverse (hModel.comp eModel.maps_forward)
    rangeHomeomorph := L
    range_preserves_base := ?_
    commutes := ?_ }⟩
  · intro q hq
    exact N.range_preserves_base (q.1, c.forward q.2) ⟨hq.1, mem_univ _⟩
  · intro q hq
    let w := (q.1, eModel.forward q.2)
    have hw : w ∈ C ×ˢ Tgraph.model := ⟨hq.1, eModel.maps_forward hq.2⟩
    have hm : w ∈ C ×ˢ N.domain.model := ⟨hw.1, N.domain.modelParts_subset none hw.2⟩
    have hg : Tgraph.homeomorph.forward w ∈ G := (Tgraph.homeomorph.maps_forward hw).2
    have he : f.compressedGraphMap (domain.homeomorph.forward q) = N.domain.homeomorph.forward w := e.invOn.2 hg
    have h := N.commutes w hm
    rw [← he] at h
    change (splitAtEquiv 1 n (f.compressedGraphMap (domain.homeomorph.forward q)).2).1 =
      (N.rangeHomeomorph.forward (q.1, N.modelFunction w.2)).2 at h
    rw [f.firstCoordinate_compressedGraphMap] at h
    change f.toFun (domain.homeomorph.forward q) =
      c.inverse (N.rangeHomeomorph.forward (q.1, c.forward (c.inverse (N.modelFunction w.2)))).2
    rw [c.invOn.2 (hModel hw.2), ← h, c.invOn.1 (mem_univ _)]

end LeanOMIN
