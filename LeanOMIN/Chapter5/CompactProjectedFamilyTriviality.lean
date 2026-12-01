import LeanOMIN.Chapter5.FamilyFiberTrivialization
import LeanOMIN.Chapter5.ProjectedFamilyLift
import LeanOMIN.Chapter5.ProjectedFamilyLineBase
import LeanOMIN.Chapter5.ProjectedFamilyModels
import LeanOMIN.Chapter5.ProjectedFamilyStacks

/-!
# Compact projected family triviality

The compact case of Coste 5.24 is an induction on the number of unmarked
coordinates. The shear leaves the first coordinate in each fiber unchanged.
The prism lift preserves the projection of the new model to the old one.
-/

open Set Filter Function Geometry

namespace LeanOMIN

/-- Type-local triviality of a compact family over its first fiber coordinate. -/
def OMinStructure.HasCompactProjectedFamilyTriviality (S : OMinStructure) (m n : ℕ) (ι : Type*) : Prop :=
  ∀ (p : DefinableType S m)
    {X : Set (Rn m × Rn (1 + n))} {Y : ι → Set (Rn m × Rn (1 + n))}
    (hX : DefinableSetOf S.Definable X), (∀ i, DefinableSetOf S.Definable (Y i)) → (∀ i, Y i ⊆ X) →
      (∀ᶠ t in p.toFilter, IsCompact (familySlice X t)) →
      ∃ C, p.large C ∧ ∃ T : DefinableFunctionTrivialization S (S.firstCoordinateFamilyMap hX) Y C,
        EqOn T.modelFunction (fun z => (splitAtEquiv 1 n z).1) T.domain.model

set_option maxHeartbeats 850000 in
private theorem OMinStructure.hasCompactProjectedFamilyTriviality_succ (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ}
    (hInd : ∀ (κ : Type) [Finite κ], S.HasCompactProjectedFamilyTriviality m n κ)
    (ι : Type*) [Finite ι] : S.HasCompactProjectedFamilyTriviality m (n + 1) ι := by
  classical
  intro p X Y hX hY hSub hCompact
  let A := encodeSet (Rn m × Rn (1 + (n + 1))) X
  let parts (i : ι) := encodeSet (Rn m × Rn (1 + (n + 1))) (Y i)
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let sets := List.ofFn fun j => parts (eι.symm j)
  have hPartsSub (i : ι) : parts i ⊆ A := preimage_mono (hSub i)
  have hSets : ∀ R ∈ sets, S.Definable R ∧ R ⊆ A := by
    intro R hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
    exact ⟨hY (eι.symm j), hPartsSub _⟩
  have hPartsMem (i : ι) : parts i ∈ sets :=
    List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  have hAcompact : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A) := by
    refine hCompact.mono fun t ht => ?_
    change IsCompact (familySlice (coordinateFamily A) t)
    simpa only [A, coordinateFamily_encodeSet] using ht
  obtain ⟨q, F, hF, hFin, hFront, hNear, ⟨D⟩⟩ := S.exists_projectedFamilyStacks hX sets hSets
  let η := parameterPolynomialShear 1 q
  let e := fiberwiseHomeomorph m η
  let A' := e '' A
  let Y' (i : ι) := e '' parts i
  let targets := (A :: sets).map fun B => e '' B
  let P := prefixProjection (m + (1 + n)) 1 F
  have hP : S.Definable P := S.definable_projection hF
  have hPDef := definable_coordinateFamily hP
  let BCell := {b // b ∈ D.base.cells}
  have hFinCells : {b | b ∈ D.base.cells}.Finite := by
    have he : {b | b ∈ D.base.cells} = (D.base.cells.toFinset : Set _) := by
      ext b
      exact List.mem_toFinset.symm
    rw [he]
    exact D.base.cells.toFinset.finite_toSet
  letI : Finite BCell := hFinCells.to_subtype
  have hCellDef (b : BCell) : DefinableSetOf S.Definable (D.baseCellFamily b) :=
    definable_coordinateFamily (S.definable_inter b.val.definable hP)
  have hCellSub (b : BCell) : D.baseCellFamily b ⊆ coordinateFamily P := fun _ h => h.2
  have hFP : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t F) :=
    hAcompact.mono fun t ht => (hNear t ht).1
  have hPCompact : ∀ᶠ t in p.toFilter, IsCompact (familySlice (coordinateFamily P) t) := by
    refine hFP.mono fun t ht => ?_
    change IsCompact (coordinateFiber t (prefixProjection (m + (1 + n)) 1 F))
    rw [coordinateFiber_prefixProjection_last (m := m) (n := 1 + n)]
    exact isCompact_prefixProjection ht
  obtain ⟨C₀, hC₀, T₀, hT₀⟩ := hInd BCell p hPDef hCellDef hCellSub hPCompact
  obtain ⟨U, hU, hUComp⟩ := p.mem_toFilter_iff.mp hFP
  let C := C₀ ∩ U
  have hC := p.large_inter hC₀ hU
  have hCDef := p.large_definable hC
  have hCComp (t : Rn m) (ht : t ∈ C) : IsCompact (coordinateFiber t F) := hUComp ht.2
  let T := T₀.restrict hCDef inter_subset_left
  obtain ⟨t₀, ht₀⟩ := p.large_nonempty hC
  have hPSlice : IsCompact (familySlice (coordinateFamily P) t₀) := by
    change IsCompact (coordinateFiber t₀ (prefixProjection (m + (1 + n)) 1 F))
    rw [coordinateFiber_prefixProjection_last (m := m) (n := 1 + n)]
    exact isCompact_prefixProjection (hCComp t₀ ht₀)
  obtain ⟨K, I, hK, E, hSpace, hParts, hModel⟩ := T.exists_projectedTriangulatedModel hCDef
    (T.domain.isCompact_model_of_isCompact_fiber ht₀ hPSlice) hT₀
  obtain ⟨b, hPos, hMap⟩ := D.exists_stackLabels ht₀ hK E.domain hSpace I hParts
  let φ : Rn m × Rn (1 + n) → Rn (1 + n) := E.domain.forwardFamily.toFun
  have hKDef : S.Definable K.space := hSpace ▸ E.domain.definable_model
  have hφ : S.DefinableMap (C ×ˢ K.space) φ := by
    change S.DefinableMap (C ×ˢ K.space) (Prod.snd ∘ E.domain.homeomorph.forward)
    rw [← hSpace]
    exact E.domain.forwardFamily.definable_toFun
  have hφCont (t : Rn m) (ht : t ∈ C) : ContinuousOn (fun x => φ (t, x)) K.space :=
    E.domain.homeomorph.continuous_forward.snd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht, hSpace.symm ▸ hx⟩)
  have hφBij (t : Rn m) (ht : t ∈ C) :
      BijOn (fun u => φ (t, u)) K.space (coordinateFiber t P) := by
    change BijOn (fun u => (E.domain.homeomorph.forward (t, u)).2) K.space (familySlice (coordinateFamily P) t)
    rw [← hSpace]
    exact E.domain.bijOn_forwardSlice ht
  have hKCompact : IsCompact K.space :=
    hSpace ▸ E.domain.isCompact_model_of_isCompact_fiber ht₀ hPSlice
  have hAmem : A' ∈ targets := List.mem_map_of_mem List.mem_cons_self
  have hYmem (i : ι) : Y' i ∈ targets := List.mem_map_of_mem (List.mem_cons_of_mem _ (hPartsMem i))
  have hYSub (i : ι) : Y' i ⊆ A' := image_mono (hPartsSub i)
  have hA'Def : S.Definable A' := S.definable_image
    (S.definable_restrict (B := A) (subset_univ A) hX
      (S.definableMap_fiberwiseHomeomorph m (S.definableMap_parameterPolynomialShear 1 q)))
  have hSlice (Z : Set (Rn (m + (1 + (n + 1))))) (t : Rn m) :
      coordinateFiber t (e '' Z) = η '' coordinateFiber t Z :=
    coordinateFiber_image_fiberwiseHomeomorph η t Z
  have hANear : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A') ∧
      prefixProjection (1 + n) 1 (coordinateFiber t A') ⊆ prefixProjection (1 + n) 1 (coordinateFiber t F) := by
    refine hAcompact.mono fun t ht => ?_
    exact ⟨(hSlice A t).symm ▸ ht.image η.continuous, (hNear t ht).2.symm.subset⟩
  obtain ⟨B, hB, hBC, M, G, hM, hMcompact, hMProj, hG, f, hfCont, hfBij, hfProj, hfCompat⟩ :=
    D.exists_liftedCompatibleFamilyModel p hC hK hKDef hKCompact hφ hφCont hφBij hCComp
      hFin b hPos hMap hA'Def hAmem hYmem hYSub hANear (fun t _ => hFront _ hAmem t)
  let X' := coordinateFamily A'
  have hX'D := definable_restrictFamily (definable_coordinateFamily hA'Def) (p.large_definable hB)
  let V : DefinableFamilyMap S (restrictFamily X' B) (restrictFamily X B) := {
    toFun := fun w => η.symm w.2
    definable_domain := hX'D
    definable_toFun := S.definable_comp
      (S.definable_restrict (subset_univ _) hX'D (S.definableMap_prod_snd _ _))
      (S.definableMap_parameterPolynomialShear_symm 1 q) (mapsTo_univ _ _)
    mapsInto := fun w hw => by
      refine ⟨hw.1, ?_⟩
      have hz : w.2 ∈ coordinateFiber w.1 A' := hw.2
      rw [hSlice, η.image_eq_preimage_symm] at hz
      have hx : (w.1, η.symm w.2) ∈ coordinateFamily A := hz
      simpa only [A, coordinateFamily_encodeSet] using hx }
  let f₀ := V.comp f
  have hInverse (t : Rn m) :
      BijOn η.symm (coordinateFiber t A') (familySlice X t) := by
    rw [hSlice]
    have h : coordinateFiber t A = familySlice X t := by
      change familySlice (coordinateFamily A) t = familySlice X t
      simp only [A, coordinateFamily_encodeSet]
    rw [h]
    have hE : η.symm '' (η '' familySlice X t) = familySlice X t := by
      rw [image_image]
      simp only [Homeomorph.symm_apply_apply, image_id']
    exact ⟨fun z hz => hE ▸ mem_image_of_mem _ hz, η.symm.injective.injOn,
      fun z hz => hE.symm ▸ hz⟩
  have h₀Cont (t : Rn m) (ht : t ∈ B) :
      ContinuousOn (fun u => f₀.toFun (t, u)) M := η.symm.continuous.comp_continuousOn (hfCont t ht)
  have h₀Bij (t : Rn m) (ht : t ∈ B) :
      BijOn (fun u => f₀.toFun (t, u)) M (familySlice X t) := (hInverse t).comp (hfBij t ht)
  have h₀Compat (i : ι) (t : Rn m) (ht : t ∈ B) (u : Rn (1 + (n + 1))) (hu : u ∈ M) :
      (t, f₀.toFun (t, u)) ∈ Y i ↔ u ∈ G i := by
    have hS : coordinateFiber t (Y' i) = η '' familySlice (Y i) t := by
      rw [hSlice]
      change η '' (familySlice (coordinateFamily (parts i)) t) = _
      rw [coordinateFamily_encodeSet]
    have hCompat := hfCompat i t ht u hu
    change (f.toFun (t, u) ∈ coordinateFiber t (Y' i)) ↔ u ∈ G i at hCompat
    rw [hS, η.image_eq_preimage_symm] at hCompat
    exact hCompat
  obtain ⟨L, hL, hLB, J, hJModel, hJForward⟩ :=
    p.exists_trivialization_of_compact_bijective_slices_with_forward hB hX hM hMcompact
      (fun i => (hG i).1) (fun i => (hG i).2) f₀ h₀Cont h₀Bij h₀Compat
  let E' := E.restrict (p.large_definable hL) (hLB.trans hBC)
  refine ⟨L, hL, {
    domain := J
    modelFunction := fun z => (splitAtEquiv 1 (n + 1) z).1
    definable_modelFunction := S.definableMap_coordinateEmbedding (Fin.castAddEmb (n + 1)) J.definable_model
    rangeHomeomorph := E'.rangeHomeomorph
    range_preserves_base := E'.range_preserves_base
    commutes := ?_ }, fun _ _ => rfl⟩
  rintro ⟨t, u⟩ ⟨ht, hu⟩
  have htB := hLB ht
  have htC := hBC htB
  have huM : u ∈ M := hJModel ▸ hu
  have huK : prefixLinearMap (1 + n) u ∈ K.space := hMProj huM
  have huE : prefixLinearMap (1 + n) u ∈ E.domain.model := hSpace.symm ▸ huK
  have hE := E.commutes (t, prefixLinearMap (1 + n) u) ⟨htC, huE⟩
  rw [hModel huE] at hE
  change (splitAtEquiv 1 n (φ (t, prefixLinearMap (1 + n) u))).1 =
    (E.rangeHomeomorph.forward (t, (splitAtEquiv 1 n (prefixLinearMap (1 + n) u)).1)).2 at hE
  have hProj : prefixLinearMap (1 + n) (f.toFun (t, u)) = φ (t, prefixLinearMap (1 + n) u) :=
    hfProj t htB u huM
  rw [← hProj] at hE
  simp only [firstCoordinate_prefixLinearMap] at hE
  change (splitAtEquiv 1 (n + 1) (J.homeomorph.forward (t, u)).2).1 =
    (E.rangeHomeomorph.forward (t, (splitAtEquiv 1 (n + 1) u).1)).2
  rw [hJForward]
  change (splitAtEquiv 1 (n + 1) (η.symm (f.toFun (t, u)))).1 = _
  rw [firstBlock_eq_scalarToRn1, parameterPolynomialShear_symm_first]
  simpa only [firstBlock_eq_scalarToRn1] using hE

private theorem OMinStructure.compactProjectedFamilyTriviality_smallIndex (S : OMinStructure)
    [DefinableRealField S] (m n : ℕ) :
    ∀ (ι : Type) [Finite ι], S.HasCompactProjectedFamilyTriviality m n ι := by
  induction n with
  | zero =>
    intro ι _ p X Y hX hY _ _
    exact S.exists_firstCoordinateTrivialization_zero_fiber_near_type p hX hY
  | succ n ih => intro ι _; exact S.hasCompactProjectedFamilyTriviality_succ ih ι

/-- Compact families in every finite dimension admit compatible local
trivializations preserving the first coordinate up to a line homeomorphism. -/
theorem OMinStructure.hasCompactProjectedFamilyTriviality (S : OMinStructure)
    [DefinableRealField S] (m n : ℕ) (ι : Type*) [Finite ι] : S.HasCompactProjectedFamilyTriviality m n ι := by
  cases n with
  | zero =>
    intro p X Y hX hY _ _
    exact S.exists_firstCoordinateTrivialization_zero_fiber_near_type p hX hY
  | succ n => exact S.hasCompactProjectedFamilyTriviality_succ (S.compactProjectedFamilyTriviality_smallIndex m n) ι

end LeanOMIN
