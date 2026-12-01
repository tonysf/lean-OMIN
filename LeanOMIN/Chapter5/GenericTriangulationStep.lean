import LeanOMIN.Chapter5.ProjectedFamilyLift
import LeanOMIN.Chapter5.FamilyFiberTrivialization

/-!
# The generic triangulation induction

The successor step descends to real compact fibers on a large set, applies
one shear and projects, and uses the lower-dimensional triangulation
hypothesis for the projected family. Uniform prism assembly lifts the
result. Only real fibers use topological compactness.
-/

open Set Filter Function Geometry
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

private theorem definableMap_shearInverse_family (S : OMinStructure) {m n : ℕ}
    (q : Fin n → Polynomial ℝ) {X : Set (Rn m × Rn (n + 1))}
    (hX : DefinableSetOf S.Definable X) :
    S.DefinableMap X (fun p => (polynomialShear q).symm p.2) := by
  have hy := S.definable_restrict (B := X) (subset_univ X) hX (S.definableMap_prod_snd (Rn m) (Rn (n + 1)))
  exact S.definable_comp hy (S.definableMap_polynomialShear_symm q) (mapsTo_univ _ _)

/-- The successor step for closed bounded generic triangulation. -/
theorem OMinStructure.hasClosedBoundedGenericTriangulation_succ (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ}
    (hInd : ∀ (κ : Type) [Finite κ], S.HasClosedBoundedGenericTriangulation m n κ)
    (ι : Type*) [Finite ι] : S.HasClosedBoundedGenericTriangulation m (n + 1) ι := by
  classical
  intro p X Y hX hY hSub hClosed hBound
  let A := encodeSet (Rn m × Rn (n + 1)) X
  let parts (i : ι) := encodeSet (Rn m × Rn (n + 1)) (Y i)
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let sets := List.ofFn (fun j => parts (eι.symm j))
  have hPartsSub (i : ι) : parts i ⊆ A := preimage_mono (hSub i)
  have hSets : ∀ R ∈ sets, S.Definable R ∧ R ⊆ A := by
    intro R hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
    exact ⟨hY (eι.symm j), hPartsSub _⟩
  have hPartsMem (i : ι) : parts i ∈ sets := List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  have hBnd : HasCoordinateBound (p.fiber X) := by
    refine ⟨2, by norm_num, fun u hu i => ?_⟩
    exact (abs_le.mpr (hBound u hu i)).trans_lt (by norm_num)
  have hCompact : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A) := by
    have hc := (DefinableGerm.genericFiber_closed_bounded_iff_eventually_isCompact (l := p.toFilter) hX).mp ⟨hClosed, hBnd⟩
    exact hc.mono fun t ht => by
      change IsCompact {u | (t, u) ∈ coordinateFamily A}
      simpa only [A, coordinateFamily_encodeSet] using ht
  obtain ⟨q, _, hF, hFin, hNear, ⟨D⟩⟩ := S.exists_parameterShearedFrontierStacks_near_type p hX hCompact sets hSets
  let e := parameterPolynomialShear m q
  let A' := e '' A
  let Y' (i : ι) := e '' parts i
  let targets := (A :: sets).map fun B => e '' B
  let F := fiberwiseFrontierUnion (m := m) (d := n + 1) targets
  let P := prefixProjection (m + n) 1 F
  have hFinCells : {b | b ∈ D.base.cells}.Finite := by
    have he : {b | b ∈ D.base.cells} = (D.base.cells.toFinset : Set _) := by
      ext b
      exact List.mem_toFinset.symm
    rw [he]
    exact D.base.cells.toFinset.finite_toSet
  letI : Finite {b // b ∈ D.base.cells} := hFinCells.to_subtype
  have hPInd := hInd (Option {b // b ∈ D.base.cells})
  obtain ⟨C, hC, hFCompact, K, hK, T, hSpace, b, hPos, hMap⟩ :=
    D.exists_projectedPolyhedronTrivialization_of_genericTriangulation p hF (hNear.mono fun _ h => h.1) hPInd
  let φ : Rn m × Rn n → Rn n := T.forwardFamily.toFun
  have hKDef : S.Definable K.space := hSpace ▸ T.definable_model
  have hφ : S.DefinableMap (C ×ˢ K.space) φ := by
    change S.DefinableMap (C ×ˢ K.space) (Prod.snd ∘ T.homeomorph.forward)
    rw [← hSpace]
    exact T.forwardFamily.definable_toFun
  have hφCont (t : Rn m) (ht : t ∈ C) : ContinuousOn (fun x => φ (t, x)) K.space :=
    T.homeomorph.continuous_forward.snd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht, hSpace.symm ▸ hx⟩)
  have hφBij (t : Rn m) (ht : t ∈ C) :
      BijOn (fun u => φ (t, u)) K.space (coordinateFiber t P) := by
    change BijOn (fun u => (T.homeomorph.forward (t, u)).2) K.space (familySlice (coordinateFamily P) t)
    rw [← hSpace]
    exact T.bijOn_forwardSlice ht
  have hKComp : IsCompact K.space := by
    obtain ⟨t, ht⟩ := p.large_nonempty hC
    rw [← hSpace]
    apply T.isCompact_model_of_isCompact_fiber ht
    change IsCompact (coordinateFiber t P)
    rw [coordinateFiber_prefixProjection_last]
    exact isCompact_prefixProjection (hFCompact t ht)
  have hCompact' : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A') := by
    refine hCompact.mono fun t ht => ?_
    have he : coordinateFiber t A' = polynomialShearHomeomorph q '' coordinateFiber t A :=
      coordinateFiber_image_fiberwiseHomeomorph (polynomialShearHomeomorph q) t A
    exact he.symm ▸ ht.image (polynomialShearHomeomorph q).continuous
  have hAmem : A' ∈ targets := List.mem_map_of_mem List.mem_cons_self
  have hYmem (i : ι) : Y' i ∈ targets := List.mem_map_of_mem (List.mem_cons_of_mem _ (hPartsMem i))
  have hSub' (i : ι) : Y' i ⊆ A' := image_mono (hPartsSub i)
  have hFront (t : Rn m) (_ : t ∈ C) : fiberFrontier (coordinateFiber t A') ⊆ coordinateFiber t F := by
    change fiberFrontier (coordinateFiber t A') ⊆ coordinateFiber t (fiberwiseFrontierUnion targets)
    rw [coordinateFiber_fiberwiseFrontierUnion]
    exact (fiberFrontier_subset_frontier _).trans
      (frontier_subset_ambientFrontierUnion (List.mem_map_of_mem hAmem))
  have hA'Def : S.Definable A' := S.definable_image
    (S.definable_restrict (B := A) (subset_univ A) hX (S.definableMap_parameterPolynomialShear m q))
  obtain ⟨B, hB, _, M, G, hM, hMComp, _, hG, f, hfc, hfb, _, hfComp⟩ :=
    D.exists_liftedCompatibleFamilyModel p hC hK hKDef hKComp hφ hφCont hφBij hFCompact hFin
      b hPos hMap hA'Def hAmem hYmem hSub' (hCompact'.and (hNear.mono fun _ h => h.2.symm.subset)) hFront
  have hBDef := p.large_definable hB
  let X' := coordinateFamily A'
  let η := polynomialShearHomeomorph q
  have hShearEq (t : Rn m) : coordinateFiber t A' = η '' coordinateFiber t A :=
    coordinateFiber_image_fiberwiseHomeomorph η t A
  have hShearPart (i : ι) (t : Rn m) : coordinateFiber t (Y' i) = η '' coordinateFiber t (parts i) :=
    coordinateFiber_image_fiberwiseHomeomorph η t (parts i)
  have hX'D := definable_restrictFamily (definable_coordinateFamily hA'Def) hBDef
  let V : DefinableFamilyMap S (restrictFamily X' B) (restrictFamily X B) := {
    toFun := fun q => η.symm q.2
    definable_domain := hX'D
    definable_toFun := definableMap_shearInverse_family S q hX'D
    mapsInto := fun w hw => by
      refine ⟨hw.1, ?_⟩
      have hz : w.2 ∈ coordinateFiber w.1 A' := hw.2
      rw [hShearEq, η.image_eq_preimage_symm] at hz
      have hx : (w.1, η.symm w.2) ∈ coordinateFamily A := hz
      simpa only [A, coordinateFamily_encodeSet] using hx }
  let T' := V.comp f
  have hInverse (t : Rn m) : BijOn η.symm (coordinateFiber t A') (familySlice X t) := by
    rw [hShearEq]
    have he : (η.symm '' (η '' coordinateFiber t A)) = coordinateFiber t A := by
      rw [image_image]
      simp only [Homeomorph.symm_apply_apply, image_id']
    have h : coordinateFiber t A = familySlice X t := by
      change familySlice (coordinateFamily A) t = familySlice X t
      simp only [A, coordinateFamily_encodeSet]
    exact ⟨fun z hz => (he.trans h) ▸ mem_image_of_mem _ hz, η.symm.injective.injOn,
      fun z hz => (he.trans h).symm ▸ hz⟩
  have hTCont (t : Rn m) (ht : t ∈ B) : ContinuousOn (fun u => T'.toFun (t, u)) M :=
    η.symm.continuous.comp_continuousOn (hfc t ht)
  have hTBij (t : Rn m) (ht : t ∈ B) : BijOn (fun u => T'.toFun (t, u)) M (familySlice X t) :=
    (hInverse t).comp (hfb t ht)
  have hTComp (i : ι) (t : Rn m) (ht : t ∈ B) (u : Rn (n + 1)) (hu : u ∈ M) :
      (t, T'.toFun (t, u)) ∈ Y i ↔ u ∈ G i := by
    let w := f.toFun (t, u)
    have hSh : (t, η.symm w) ∈ Y i ↔ w ∈ coordinateFiber t (Y' i) := by
      rw [hShearPart, η.image_eq_preimage_symm]
      change (t, η.symm w) ∈ Y i ↔ (t, η.symm w) ∈ coordinateFamily (parts i)
      simp only [parts, coordinateFamily_encodeSet]
    exact hSh.trans (hfComp i t ht u hu)
  obtain ⟨C', hC', _, ⟨T''⟩⟩ := p.exists_trivialization_of_compact_bijective_slices hB hX hM hMComp
    (fun i => (hG i).1) (fun i => (hG i).2) T' hTCont hTBij hTComp
  exact T''.hasCompatibleGenericTriangulation p hC' hX hClosed hBnd

end LeanOMIN
