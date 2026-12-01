import LeanOMIN.Chapter5.FiniteFunctionTypes
import LeanOMIN.Chapter5.UnitCubeCoordinates

open Set Function

namespace LeanOMIN.DefinableFunctionTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

/-- Choose the target coordinates of the model from a real reference fiber. -/
def normalizeRangeAt (T : DefinableFunctionTrivialization S f Y C) (hC : S.Definable C)
    {t₀ : Rn m} (ht₀ : t₀ ∈ C) : DefinableFunctionTrivialization S f Y C := by
  let e := T.rangeFiberHomeomorph ht₀
  let idC := DefinableHomeomorph.refl (show DefinableSetOf S.Definable C from hC)
  refine ⟨T.domain, e.forward ∘ T.modelFunction, ?_, (idC.prod e.symm).trans T.rangeHomeomorph, ?_, ?_⟩
  · exact S.definable_comp T.definable_modelFunction e.definable_forward (mapsTo_univ _ _)
  · intro q hq
    exact T.range_preserves_base (q.1, e.inverse q.2) ⟨hq.1, mem_univ _⟩
  · intro q hq
    change f.toFun (T.domain.homeomorph.forward q) =
      (T.rangeHomeomorph.forward (q.1, e.inverse (e.forward (T.modelFunction q.2)))).2
    rw [e.invOn.1 (mem_univ (T.modelFunction q.2))]
    exact T.commutes q hq

@[simp] theorem normalizeRangeAt_range_forward_at_ref (T : DefinableFunctionTrivialization S f Y C)
    (hC : S.Definable C) {t₀ : Rn m} (ht₀ : t₀ ∈ C) (y : Rn 1) :
    (T.normalizeRangeAt hC ht₀).rangeHomeomorph.forward (t₀, y) = (t₀, y) := by
  apply Prod.ext ((T.normalizeRangeAt hC ht₀).range_preserves_base (t₀, y) ⟨ht₀, mem_univ _⟩)
  exact (T.rangeFiberHomeomorph ht₀).invOn.2 (mem_univ y)

/-- A designated subfamily of constant function value supplies a fixed
point for the normalized target homeomorphism. -/
theorem normalizeRangeAt_fixed_of_part (T : DefinableFunctionTrivialization S f Y C) (hC : S.Definable C)
    {t₀ : Rn m} (ht₀ : t₀ ∈ C) (i : ι) (v : Rn 1)
    (hConst : ∀ q ∈ Y i, f.toFun q = v) (hHit : ∃ x, (t₀, x) ∈ X ∩ Y i) :
    ∀ t ∈ C, (T.normalizeRangeAt hC ht₀).rangeHomeomorph.forward (t, v) = (t, v) := by
  obtain ⟨x, hxX, hxY⟩ := hHit
  let d := T.domain.fiberHomeomorph ht₀
  let z := d.inverse x
  have hz : z ∈ T.domain.model := d.maps_inverse hxX
  have hPart := T.domain.fiberHomeomorph_mem_part ht₀ i hz
  change (t₀, d.forward z) ∈ Y i ↔ z ∈ T.domain.modelParts i at hPart
  rw [d.invOn.2 hxX] at hPart
  have hv (t : Rn m) (ht : t ∈ C) :
      (T.rangeHomeomorph.forward (t, T.modelFunction z)).2 = v := by
    have h := T.commutes (t, z) ⟨ht, hz⟩
    exact h.symm.trans (hConst _ ((T.domain.compatible i (t, z) ⟨ht, hz⟩).mpr (hPart.mp hxY)))
  let e := T.rangeFiberHomeomorph ht₀
  have he : e.forward (T.modelFunction z) = v := hv t₀ ht₀
  have hi : e.inverse v = T.modelFunction z := by
    rw [← he, e.invOn.1 (mem_univ (T.modelFunction z))]
  intro t ht
  apply Prod.ext ((T.normalizeRangeAt hC ht₀).range_preserves_base (t, v) ⟨ht, mem_univ _⟩)
  change (T.rangeHomeomorph.forward (t, e.inverse v)).2 = v
  rw [hi]
  exact hv t ht

private theorem mem_openUnitCube_one_iff {y : Rn 1} :
    y ∈ openUnitCube 1 ↔ rn1ToScalar y ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_openUnitCube_iff]
  exact ⟨fun h => h 0, fun h i => Subsingleton.elim 0 i ▸ h⟩

private theorem rangeFiber_mem_unit_iff (T : DefinableFunctionTrivialization S f Y C)
    {t : Rn m} (ht : t ∈ C)
    (ha : T.rangeHomeomorph.forward (t, scalarToRn1 (-1)) = (t, scalarToRn1 (-1)))
    (hb : T.rangeHomeomorph.forward (t, scalarToRn1 1) = (t, scalarToRn1 1)) (y : Rn 1) :
    (T.rangeFiberHomeomorph ht).forward y ∈ openUnitCube 1 ↔ y ∈ openUnitCube 1 := by
  let e := T.rangeFiberHomeomorph ht
  let h (z : ℝ) := rn1ToScalar (e.forward (scalarToRn1 z))
  have hcont : Continuous h := (continuous_apply 0).comp
    ((continuousOn_univ.mp e.continuous_forward).comp (continuous_pi fun _ => continuous_id))
  have hInv : Injective rn1ToScalar := realEquivRn1.symm.injective
  have hFwd : Injective scalarToRn1 := realEquivRn1.injective
  have hinj : Injective h := hInv.comp ((injOn_univ.mp e.bijOn.injOn).comp hFwd)
  have ha' : h (-1) = -1 := by
    change rn1ToScalar (T.rangeHomeomorph.forward (t, scalarToRn1 (-1))).2 = -1
    rw [ha, rn1ToScalar_scalarToRn1]
  have hb' : h 1 = 1 := by
    change rn1ToScalar (T.rangeHomeomorph.forward (t, scalarToRn1 1)).2 = 1
    rw [hb, rn1ToScalar_scalarToRn1]
  have hmono : StrictMono h := by
    rcases hcont.strictMono_of_inj hinj with hMono | hAnti
    · exact hMono
    · have hFalse := hAnti (show (-1 : ℝ) < 1 by norm_num)
      rw [ha', hb'] at hFalse
      linarith
  rw [mem_openUnitCube_one_iff, mem_openUnitCube_one_iff]
  have hY : h (rn1ToScalar y) = rn1ToScalar (e.forward y) := by
    change rn1ToScalar (e.forward (scalarToRn1 (rn1ToScalar y))) = _
    rw [scalarToRn1_rn1ToScalar]
  change rn1ToScalar (e.forward y) ∈ Ioo (-1 : ℝ) 1 ↔ rn1ToScalar y ∈ Ioo (-1 : ℝ) 1
  rw [← hY]
  have hlo : -1 < h (rn1ToScalar y) ↔ -1 < rn1ToScalar y := by
    conv_lhs => rw [← ha']
    exact hmono.lt_iff_lt
  have hup : h (rn1ToScalar y) < 1 ↔ rn1ToScalar y < 1 := by
    conv_lhs => rw [← hb']
    exact hmono.lt_iff_lt
  exact and_congr hlo hup

/-- A parameter-preserving line homeomorphism fixing the two endpoints
restricts to a homeomorphism of the compressed line. -/
def rangeOnUnitCube (T : DefinableFunctionTrivialization S f Y C) (hC : S.Definable C)
    (ha : ∀ t ∈ C, T.rangeHomeomorph.forward (t, scalarToRn1 (-1)) = (t, scalarToRn1 (-1)))
    (hb : ∀ t ∈ C, T.rangeHomeomorph.forward (t, scalarToRn1 1) = (t, scalarToRn1 1)) :
    DefinableHomeomorph S (C ×ˢ openUnitCube 1) (C ×ˢ openUnitCube 1) := by
  have hDef : DefinableSetOf S.Definable (C ×ˢ openUnitCube 1) := S.definable_prod hC (S.definable_openUnitCube 1)
  refine T.rangeHomeomorph.restrict (fun _ h => ⟨h.1, mem_univ _⟩) (fun _ h => ⟨h.1, mem_univ _⟩)
    hDef hDef (fun q hq => ?_)
  change (T.rangeHomeomorph.forward q).1 ∈ C ∧ (T.rangeHomeomorph.forward q).2 ∈ openUnitCube 1 ↔
    q.1 ∈ C ∧ q.2 ∈ openUnitCube 1
  have he := T.rangeFiber_mem_unit_iff hq.1 (ha q.1 hq.1) (hb q.1 hq.1) q.2
  rw [T.range_preserves_base q hq]
  exact and_congr_right (fun _ => he)

end LeanOMIN.DefinableFunctionTrivialization
