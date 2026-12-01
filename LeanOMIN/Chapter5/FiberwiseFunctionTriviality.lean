import LeanOMIN.Chapter5.FunctionFamilyCompactification
import LeanOMIN.Chapter5.LowDimensionalTypeHardt

open Set Function

namespace LeanOMIN

/-- Exercise 5.21 in the product coordinates used for family maps. -/
theorem DefinableFamilyMap.exists_continuous_base_partition {S : OMinStructure} {m n k : ℕ}
    {X : Set (Rn m × Rn n)} {Z : Set (Rn m × Rn k)} (f : DefinableFamilyMap S X Z)
    (hFiber : ∀ t : Rn m, ContinuousOn (fun x => f.toFun (t, x)) (familyFiber X t)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, ContinuousOn f.toFun (restrictFamily X C) := by
  let A := encodeSet (Rn m × Rn n) X
  let F (z : Rn (m + n)) := f.toFun (splitAtEquiv m n z)
  have hF : S.DefinableMap A F := (S.definableMap_iff_encoded).mp f.definable_toFun
  have he (t : Rn m) (x : Rn n) : splitAtEquiv m n (Fin.append t x) = (t, x) := by
    rw [← splitAtEquiv_symm_apply, Equiv.apply_symm_apply]
  have hEqFiber (t : Rn m) : coordinateFiber t A = familyFiber X t := by
    ext x
    change (splitAtEquiv m n (Fin.append t x) ∈ X) ↔ (t, x) ∈ X
    rw [he]
  have hCFiber (t : Rn m) :
      ContinuousOn (fun x : Rn n => F (Fin.append t x)) (coordinateFiber t A) := by
    simpa only [F, hEqFiber, he] using hFiber t
  obtain ⟨P, hFin, hDisj, hCovers, hPieces⟩ := S.exists_continuous_restrictBase_partition hF hCFiber
  refine ⟨P, ⟨hFin, hDisj, hCovers, fun C hC => (hPieces C hC).1,
    fun C hC => (hPieces C hC).2.1⟩, fun C hC => ?_⟩
  have hMap : MapsTo (fun q : Rn m × Rn n => Fin.append q.1 q.2) (restrictFamily X C) (LeanOMIN.restrictBase A C) := by
    intro q hq
    apply fin_append_mem_restrictBase.mpr
    refine ⟨?_, hq.1⟩
    change splitAtEquiv m n (Fin.append q.1 q.2) ∈ X
    rw [he]
    exact hq.2
  have h := (hPieces C hC).2.2.comp (Fin.continuous_append m n).continuousOn hMap
  simpa only [comp_def, F, he, Prod.mk.eta] using h

private def DefinableFamilyMap.restrictScalarDomain {S : OMinStructure} {m n : ℕ}
    {X : Set (Rn m × Rn n)} (f : DefinableFamilyMap S X (FullLineFamily m))
    {B : Set (Rn m)} (hB : S.Definable B) : DefinableFamilyMap S (restrictFamily X B) (FullLineFamily m) where
  toFun := f.toFun
  definable_domain := definable_restrictFamily f.definable_domain hB
  definable_toFun := S.definable_restrict (fun _ hx => hx.2)
    (definable_restrictFamily f.definable_domain hB) f.definable_toFun
  mapsInto := fun _ _ => mem_univ _

namespace DefinableFunctionTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)} {B C : Set (Rn m)}

/-- Over a smaller base the ambient domain can be restored after restricting
the family to a set containing that base. -/
def restoreBase (hB : S.Definable B) (hCB : C ⊆ B)
    (T : DefinableFunctionTrivialization S (f.restrictScalarDomain hB) (fun i => restrictFamily (Y i) B) C) :
    DefinableFunctionTrivialization S f Y C := by
  have hEq : restrictFamily (restrictFamily X B) C = restrictFamily X C := by
    ext q
    change (q.1 ∈ C ∧ q.1 ∈ B ∧ q ∈ X) ↔ (q.1 ∈ C ∧ q ∈ X)
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hCB h.1, h.2⟩⟩
  let H := T.domain.homeomorph
  let e : DefinableHomeomorph S (C ×ˢ T.domain.model) (restrictFamily X C) := {
    forward := H.forward
    inverse := H.inverse
    maps_forward := by rw [← hEq]; exact H.maps_forward
    maps_inverse := by rw [← hEq]; exact H.maps_inverse
    invOn := by rw [← hEq]; exact H.invOn
    definable_forward := H.definable_forward
    definable_inverse := by rw [← hEq]; exact H.definable_inverse
    continuous_forward := H.continuous_forward
    continuous_inverse := by rw [← hEq]; exact H.continuous_inverse }
  refine ⟨⟨T.domain.model, T.domain.definable_model, T.domain.modelParts, T.domain.definable_modelParts,
    T.domain.modelParts_subset, e, T.domain.preserves_base, ?_⟩,
    T.modelFunction, T.definable_modelFunction, T.rangeHomeomorph, T.range_preserves_base, T.commutes⟩
  intro i q hq
  have hIn : (H.forward q).1 ∈ B := hCB (T.domain.preserves_base q hq ▸ hq.1)
  have h := T.domain.compatible i q hq
  change ((H.forward q).1 ∈ B ∧ H.forward q ∈ Y i) ↔ q.2 ∈ T.domain.modelParts i at h
  exact (and_iff_right hIn).symm.trans h

end DefinableFunctionTrivialization

/-- The projected compact case implies Coste 5.24 for functions continuous
on each real fiber. Exercise 5.21 supplies joint continuity on base pieces. -/
theorem OMinStructure.exists_fiberwiseFunctionTrivialization_partition_of_closedBounded_projection
    (S : OMinStructure) {m n : ℕ} {ι : Type*}
    (hProj : S.HasClosedBoundedProjectedTrivializations m n (Option (ι ⊕ Bool)))
    {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hf : ∀ t, ContinuousOn (fun x => f.toFun (t, x)) (familyFiber X t))
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hSub : ∀ i, Y i ⊆ X) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) := by
  obtain ⟨P, hP, hContinuous⟩ := f.exists_continuous_base_partition hf
  apply S.exists_functionTrivialization_partition_of_type_local
  intro p
  obtain ⟨B, hB, hBLarge⟩ := hP.exists_large_piece p p.large_univ
  let hBd := hP.definable B hB
  let fB := f.restrictScalarDomain hBd
  let YB i := restrictFamily (Y i) B
  have hDef (i) : DefinableSetOf S.Definable (YB i) := definable_restrictFamily (hY i) hBd
  have hYB (i) : YB i ⊆ restrictFamily X B := fun _ h => ⟨h.1, hSub i h.2⟩
  obtain ⟨Q, hQ, hTriv⟩ := S.exists_functionTrivialization_partition_of_closedBounded_projection hProj
    (f := fB) (hContinuous B hB) hDef hYB
  obtain ⟨A, hA, hALarge⟩ := hQ.exists_large_piece p p.large_univ
  obtain ⟨T⟩ := hTriv A hA
  have hD : p.large (A ∩ B) := p.large_inter hALarge hBLarge
  let T' := T.restrict (p.large_definable hD) inter_subset_left
  exact ⟨A ∩ B, hD, ⟨T'.restoreBase hBd inter_subset_right⟩⟩

end LeanOMIN
