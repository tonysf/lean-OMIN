import LeanOMIN.Chapter5.FamilyFiberMaps
import LeanOMIN.Chapter5.HardtReduction

/-!
# From fiberwise charts to a compatible trivialization

A definable family of continuous bijections from a fixed compact model can
be restricted to a large base on which it is a definable homeomorphism.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {m n : ℕ} {ι : Type*}
variable {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
variable {B : Set (Rn m)} {M : Set (Rn n)} {G : ι → Set (Rn n)}

/-- Restrict fiberwise charts to a large base, keeping the model and forward map. -/
theorem exists_trivialization_of_compact_bijective_slices_with_forward [DefinableRealField S]
    (p : DefinableType S m) (hB : p.large B) (hX : DefinableSetOf S.Definable X)
    (hM : S.Definable M) (hCompact : IsCompact M)
    (hG : ∀ i, S.Definable (G i)) (hGM : ∀ i, G i ⊆ M)
    (f : DefinableFamilyMap S (B ×ˢ M) (restrictFamily X B))
    (hCont : ∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) M)
    (hBij : ∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) M (familySlice X t))
    (hCompat : ∀ i t, t ∈ B → ∀ u ∈ M, (t, f.toFun (t, u)) ∈ Y i ↔ u ∈ G i) :
    ∃ C, p.large C ∧ C ⊆ B ∧ ∃ T : DefinableFamilyTrivialization S X Y C,
      T.model = M ∧ ∀ t u, T.homeomorph.forward (t, u) = (t, f.toFun (t, u)) := by
  classical
  let A := B ×ˢ M
  let Z := restrictFamily X B
  have hA (t : Rn m) : familySlice A t = if t ∈ B then M else ∅ := by
    by_cases ht : t ∈ B <;> ext u <;> simp [familySlice, A, ht]
  have hZ (t : Rn m) : familySlice Z t = if t ∈ B then familySlice X t else ∅ := by
    by_cases ht : t ∈ B <;> ext u <;> simp [familySlice, Z, restrictFamily, ht]
  have hCompA (t : Rn m) : IsCompact (familySlice A t) := by
    by_cases ht : t ∈ B
    · simpa only [hA, if_pos ht] using hCompact
    · simp only [hA, if_neg ht, isCompact_empty]
  have hContA (t : Rn m) : ContinuousOn (fun u => f.toFun (t, u)) (familySlice A t) := by
    by_cases ht : t ∈ B
    · simpa only [hA, if_pos ht] using hCont t ht
    · simp only [hA, if_neg ht, continuousOn_empty]
  have hBijA (t : Rn m) : BijOn (fun u => f.toFun (t, u)) (familySlice A t) (familySlice Z t) := by
    by_cases ht : t ∈ B
    · simpa only [hA, hZ, if_pos ht] using hBij t ht
    · simp only [hA, hZ, if_neg ht, bijOn_empty]
  have hZDef : DefinableSetOf S.Definable Z := definable_restrictFamily hX (p.large_definable hB)
  obtain ⟨g, hg, hInv⟩ := f.exists_inverse_of_bijOn_slices hZDef hCompA hContA hBijA
  have hfGen : Continuous (f.genericMap p.toFilter) :=
    f.genericMap_continuous_iff_eventually.mpr (Eventually.of_forall hContA)
  have hgGen : Continuous (g.genericMap p.toFilter) :=
    g.genericMap_continuous_iff_eventually.mpr (Eventually.of_forall hg)
  obtain ⟨U, hU, hUCont⟩ := (f.genericMap_continuous_iff_exists_large_restrictedMap p).mp hfGen
  obtain ⟨V, hV, hVCont⟩ := (g.genericMap_continuous_iff_exists_large_restrictedMap p).mp hgGen
  let C := B ∩ (U ∩ V)
  have hC : p.large C := p.large_inter hB (p.large_inter hU hV)
  have hCDef := p.large_definable hC
  have hDom : C ×ˢ M ⊆ A := fun _ h => ⟨h.1.1, h.2⟩
  have hCod : restrictFamily X C ⊆ Z := fun _ h => ⟨h.1.1, h.2⟩
  have hfDef : S.DefinableMap (C ×ˢ M) f.toFun :=
    S.definable_restrict hDom (S.definable_prod hCDef hM) f.definable_toFun
  have hgDef : S.DefinableMap (restrictFamily X C) g.toFun :=
    S.definable_restrict hCod (definable_restrictFamily hX hCDef) g.definable_toFun
  refine ⟨C, hC, inter_subset_left, {
    model := M
    definable_model := hM
    modelParts := G
    definable_modelParts := hG
    modelParts_subset := hGM
    homeomorph := {
      forward := fun q => (q.1, f.toFun q)
      inverse := fun q => (q.1, g.toFun q)
      maps_forward := fun q hq => ⟨hq.1, (f.mapsInto q (hDom hq)).2⟩
      maps_inverse := fun q hq => ⟨hq.1, (g.mapsInto q (hCod hq)).2⟩
      invOn := ⟨fun q hq => Prod.ext rfl ((hInv q.1).1 (hDom hq)),
        fun q hq => Prod.ext rfl ((hInv q.1).2 (hCod hq))⟩
      definable_forward := S.definableMap_prodMk
        (S.definable_restrict (subset_univ _) (S.definable_prod hCDef hM)
          (S.definableMap_prod_fst _ _)) hfDef
      definable_inverse := S.definableMap_prodMk
        (S.definable_restrict (subset_univ _) (definable_restrictFamily hX hCDef)
          (S.definableMap_prod_fst _ _)) hgDef
      continuous_forward := continuous_fst.continuousOn.prodMk
        (((f.continuous_restrictedMap_iff U).mp hUCont).mono
          (fun _ hq => ⟨hq.1.2.1, hDom hq⟩))
      continuous_inverse := continuous_fst.continuousOn.prodMk
        (((g.continuous_restrictedMap_iff V).mp hVCont).mono
          (fun _ hq => ⟨hq.1.2.2, hCod hq⟩)) }
    preserves_base := fun _ _ => rfl
    compatible := fun i q hq => hCompat i q.1 hq.1.1 q.2 hq.2 }, rfl, fun _ _ => rfl⟩

theorem exists_trivialization_of_compact_bijective_slices [DefinableRealField S]
    (p : DefinableType S m) (hB : p.large B) (hX : DefinableSetOf S.Definable X)
    (hM : S.Definable M) (hCompact : IsCompact M)
    (hG : ∀ i, S.Definable (G i)) (hGM : ∀ i, G i ⊆ M)
    (f : DefinableFamilyMap S (B ×ˢ M) (restrictFamily X B))
    (hCont : ∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) M)
    (hBij : ∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) M (familySlice X t))
    (hCompat : ∀ i t, t ∈ B → ∀ u ∈ M, (t, f.toFun (t, u)) ∈ Y i ↔ u ∈ G i) :
    ∃ C, p.large C ∧ C ⊆ B ∧ Nonempty (DefinableFamilyTrivialization S X Y C) := by
  obtain ⟨C, hC, hCB, T, _, _⟩ :=
    p.exists_trivialization_of_compact_bijective_slices_with_forward
      hB hX hM hCompact hG hGM f hCont hBij hCompat
  exact ⟨C, hC, hCB, ⟨T⟩⟩

end LeanOMIN.DefinableType
