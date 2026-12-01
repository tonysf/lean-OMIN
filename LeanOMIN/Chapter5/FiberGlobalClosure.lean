import LeanOMIN.Chapter5.FiberClosurePartition
import LeanOMIN.Chapter5.GenericFiberClosure

/-!
# Relative closure over a large part of the base

Coste, Proposition 5.18. Relative closedness or openness in the generic
fiber is equivalent to the corresponding property of the whole family
restricted to a large part of the base.
-/

open Set Filter
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

variable {S : OMinStructure} {m n : ℕ} {A B : Set (Rn (m + n))}

/-- A finite definable cover of the base contains a set large for the type. -/
theorem DefinableType.exists_large_of_finite_cover (p : DefinableType S m)
    {P : Set (Set (Rn m))} (hFinite : P.Finite) (hCover : ⋃₀ P = univ)
    (hDef : ∀ C ∈ P, S.Definable C) : ∃ C ∈ P, p.large C := by
  letI : p.toFilter.NeBot := p.toFilter_neBot
  by_contra! hNot
  have hInter : (⋂ C ∈ P, Cᶜ) ∈ p.toFilter := (biInter_mem hFinite).mpr fun C hC =>
    p.mem_or_compl_mem_toFilter (hDef C hC) |>.resolve_left
      (fun h => hNot C hC ((p.mem_toFilter_iff_of_definable (hDef C hC)).mp h))
  have he : (⋂ C ∈ P, Cᶜ) = (∅ : Set (Rn m)) := by
    rw [← compl_iUnion₂, ← sUnion_eq_biUnion, hCover, compl_univ]
  exact Filter.empty_notMem p.toFilter (he ▸ hInter)

theorem IsFiberClosurePartition.exists_large_piece {P : Set (Set (Rn m))}
    (hP : IsFiberClosurePartition S A univ P) (p : DefinableType S m) : ∃ C ∈ P, p.large C :=
  p.exists_large_of_finite_cover hP.finite hP.cover hP.definable

private theorem restrictBase_subset_restrictBase (hAB : A ⊆ B) (C : Set (Rn m)) :
    restrictBase A C ⊆ restrictBase B C :=
  fun _ hz => ⟨hAB hz.1, hz.2⟩

/-- The ambient restricted families are relatively closed when the real fibers
are relatively closed and closure commutes with the fibers on the base piece. -/
theorem FiberClosureAgrees.isClosed_restrictBase {C : Set (Rn m)}
    (hC : FiberClosureAgrees A C) (hAB : A ⊆ B)
    (hClosed : ∀ t ∈ C, IsClosed ((Subtype.val : coordinateFiber t B → Rn n) ⁻¹' coordinateFiber t A)) :
    IsClosed ((Subtype.val : restrictBase B C → Rn (m + n)) ⁻¹' restrictBase A C) := by
  rw [isClosed_subtype_preimage_iff (restrictBase_subset_restrictBase hAB C)]
  intro z hz
  obtain ⟨⟨t, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
  rw [splitAtEquiv_symm_apply] at hz ⊢
  have hY := fin_append_mem_restrictBase.mp hz.2
  have hNear : y ∈ closure (coordinateFiber t A) := hC t hY.2 ▸ hz.1
  have hFiberSub : coordinateFiber t A ⊆ coordinateFiber t B := fun _ h => hAB h
  have hy : y ∈ coordinateFiber t A :=
    (isClosed_subtype_preimage_iff hFiberSub).mp (hClosed t hY.2) ⟨hNear, hY.1⟩
  exact fin_append_mem_restrictBase.mpr ⟨hy, hY.2⟩

private theorem isClosed_coordinateFiber_of_isClosed_restrictBase (hAB : A ⊆ B)
    {C : Set (Rn m)} (hClosed : IsClosed ((Subtype.val : restrictBase B C → Rn (m + n)) ⁻¹' restrictBase A C))
    {t : Rn m} (ht : t ∈ C) :
    IsClosed ((Subtype.val : coordinateFiber t B → Rn n) ⁻¹' coordinateFiber t A) := by
  have hSub : coordinateFiber t A ⊆ coordinateFiber t B := fun _ h => hAB h
  rw [isClosed_subtype_preimage_iff hSub]
  intro y hy
  have hNear : y ∈ closure (coordinateFiber t (restrictBase A C)) :=
    (coordinateFiber_restrictBase ht).symm ▸ hy.1
  have hMem := (isClosed_subtype_preimage_iff (restrictBase_subset_restrictBase hAB C)).mp hClosed
    ⟨closure_coordinateFiber_subset _ _ hNear, fin_append_mem_restrictBase.mpr ⟨hy.2, ht⟩⟩
  exact (fin_append_mem_restrictBase.mp hMem).1

namespace DefinableType

variable [DefinableRealField S]

/-- Coste, Proposition 5.18, for relative closedness. -/
theorem genericFiber_isClosed_iff_exists_large_restrictBase (p : DefinableType S m)
    (hA : S.Definable A) (hB : S.Definable B) (hAB : A ⊆ B) :
    IsClosed ((Subtype.val : p.fiber (coordinateFamily B) → Fin n → p.GermField) ⁻¹'
      p.fiber (coordinateFamily A)) ↔
    ∃ C, p.large C ∧
      IsClosed ((Subtype.val : restrictBase B C → Rn (m + n)) ⁻¹' restrictBase A C) := by
  rw [DefinableGerm.genericFiber_isClosed_subtype_preimage_iff_eventually hA hB hAB]
  constructor
  · intro hClose
    obtain ⟨P, hP⟩ := S.exists_fiberClosurePartition hA
    obtain ⟨D, hDP, hD⟩ := hP.exists_large_piece p
    obtain ⟨E, hE, hCloseOn⟩ := p.mem_toFilter_iff.mp hClose
    refine ⟨D ∩ E, p.large_inter hD hE, ?_⟩
    exact ((hP.agrees D hDP).mono inter_subset_left).isClosed_restrictBase hAB
      (fun t ht => hCloseOn ht.2)
  · rintro ⟨C, hC, hClosed⟩
    have hMem := (p.mem_toFilter_iff_of_definable (p.large_definable hC)).mpr hC
    exact (show ∀ᶠ t in p.toFilter, t ∈ C from hMem).mono fun _ ht =>
      isClosed_coordinateFiber_of_isClosed_restrictBase hAB hClosed ht

private theorem subtype_preimage_diff_eq_compl {α : Type*} (X Y : Set α) :
    (Subtype.val : Y → α) ⁻¹' (Y \ X) = ((Subtype.val : Y → α) ⁻¹' X)ᶜ := by
  ext y
  exact ⟨fun h => h.2, fun h => ⟨y.property, h⟩⟩

private theorem restrictBase_diff (B A : Set (Rn (m + n))) (C : Set (Rn m)) :
    restrictBase (B \ A) C = restrictBase B C \ restrictBase A C := by
  ext z
  change (z ∈ B ∧ z ∉ A) ∧ z ∈ rawProdSet m n C univ ↔
    (z ∈ B ∧ z ∈ rawProdSet m n C univ) ∧ ¬ (z ∈ A ∧ z ∈ rawProdSet m n C univ)
  tauto

/-- Coste, Proposition 5.18, for relative openness. -/
theorem genericFiber_isOpen_iff_exists_large_restrictBase (p : DefinableType S m)
    (hA : S.Definable A) (hB : S.Definable B) :
    IsOpen ((Subtype.val : p.fiber (coordinateFamily B) → Fin n → p.GermField) ⁻¹'
      p.fiber (coordinateFamily A)) ↔
    ∃ C, p.large C ∧
      IsOpen ((Subtype.val : restrictBase B C → Rn (m + n)) ⁻¹' restrictBase A C) := by
  have hDef : S.Definable (B \ A) := S.definable_inter hB (S.definable_compl hA)
  have hDiff : p.fiber (coordinateFamily (B \ A)) =
      p.fiber (coordinateFamily B) \ p.fiber (coordinateFamily A) := by
    rw [coordinateFamily_diff, diff_eq]
    change DefinableGerm.genericFiber S p.toFilter (coordinateFamily B ∩ (coordinateFamily A)ᶜ) = _
    rw [DefinableGerm.genericFiber_inter,
      DefinableGerm.genericFiber_compl (definable_coordinateFamily hA), ← diff_eq]
  have h := p.genericFiber_isClosed_iff_exists_large_restrictBase hDef hB diff_subset
  rw [hDiff, subtype_preimage_diff_eq_compl, isClosed_compl_iff] at h
  refine h.trans (exists_congr fun C => and_congr_right fun _ => ?_)
  rw [restrictBase_diff, subtype_preimage_diff_eq_compl, isClosed_compl_iff]

end DefinableType

end LeanOMIN
