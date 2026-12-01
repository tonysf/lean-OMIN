import LeanOMIN.Chapter5.FamilyBaseLift

/-!
# Lifting a projected family chart through frontier stacks

A fixed simplicial model for the projected family gives a compact model
for the full family. The lift keeps the given chart as its horizontal
projection and respects every selected target of the stack.
-/

open Set Filter Function Geometry

namespace LeanOMIN

/-- Forgetting the last coordinate leaves the first coordinate unchanged. -/
theorem firstCoordinate_prefixLinearMap {n : ℕ} (z : Rn ((1 + n) + 1)) :
    (splitAtEquiv 1 n (prefixLinearMap (1 + n) z)).1 = (splitAtEquiv 1 (n + 1) z).1 := by
  funext i
  change z (Fin.castAdd 1 (Fin.castAdd n i)) = z (Fin.castAdd (n + 1) i)
  exact congrArg z (Fin.ext rfl)

end LeanOMIN

namespace LeanOMIN.FrontierStackDecomposition

variable {S : OMinStructure} [DefinableRealField S] {m n : ℕ}
  {F : Set (Rn (m + (n + 1)))} {targets : List (Set (Rn ((m + n) + 1)))}

/-- Lift a compatible chart of the projected family through its frontier
stacks. The horizontal projection of the new chart is the given chart. -/
theorem exists_liftedCompatibleFamilyModel
    (D : FrontierStackDecomposition S (m := m + n) F targets) (p : DefinableType S m)
    {C : Set (Rn m)} (hC : p.large C) {K : SimplicialComplex ℝ (Rn n)}
    (hK : K.faces.Finite) (hKDef : S.Definable K.space) (hKCompact : IsCompact K.space)
    {φ : Rn m × Rn n → Rn n} (hφ : S.DefinableMap (C ×ˢ K.space) φ)
    (hφCont : ∀ t ∈ C, ContinuousOn (fun x => φ (t, x)) K.space)
    (hφBij : ∀ t ∈ C, BijOn (fun x => φ (t, x)) K.space (coordinateFiber t (prefixProjection (m + n) 1 F)))
    (hFCompact : ∀ t ∈ C, IsCompact (coordinateFiber t F))
    (hFinite : ∀ t u, (coordinateFiber u (coordinateFiber t F)).Finite)
    (b : SimplexFace K → {b // b ∈ D.base.cells}) (hPos : ∀ s, 0 < D.size (b s))
    (hMap : ∀ s t, t ∈ C → MapsTo (fun x => Fin.append t (φ (t, x))) s.interior (b s).val.carrier)
    {ι : Type*} {A : Set (Rn (m + (n + 1)))} {Y : ι → Set (Rn (m + (n + 1)))}
    (hA : S.Definable A) (hAmem : A ∈ targets) (hYmem : ∀ i, Y i ∈ targets) (hSub : ∀ i, Y i ⊆ A)
    (hNear : ∀ᶠ t in p.toFilter, IsCompact (coordinateFiber t A) ∧
      prefixProjection n 1 (coordinateFiber t A) ⊆ prefixProjection n 1 (coordinateFiber t F))
    (hFront : ∀ t ∈ C, fiberFrontier (coordinateFiber t A) ⊆ coordinateFiber t F) :
    ∃ B, p.large B ∧ B ⊆ C ∧
      ∃ (M : Set (Rn (n + 1))) (G : ι → Set (Rn (n + 1))), S.Definable M ∧ IsCompact M ∧
        MapsTo (prefixLinearMap n) M K.space ∧ (∀ i, S.Definable (G i) ∧ G i ⊆ M) ∧
        ∃ f : DefinableFamilyMap S (B ×ˢ M) (restrictFamily (coordinateFamily A) B),
          (∀ t ∈ B, ContinuousOn (fun u => f.toFun (t, u)) M) ∧
          (∀ t ∈ B, BijOn (fun u => f.toFun (t, u)) M (coordinateFiber t A)) ∧
          (∀ t ∈ B, ∀ u ∈ M, prefixLinearMap n (f.toFun (t, u)) = φ (t, prefixLinearMap n u)) ∧
          ∀ i t, t ∈ B → ∀ u ∈ M, (t, f.toFun (t, u)) ∈ coordinateFamily (Y i) ↔ u ∈ G i := by
  obtain ⟨E, hSize, hCut⟩ := D.exists_familySections_on_projectedPolyhedron (p.large_definable hC)
    hKCompact hφ hφCont hFCompact hFinite b hPos hMap
  obtain ⟨B₀, hB₀, hB₀C, I, hI⟩ := E.exists_uniform_restrictionIndices p hC hK
  obtain ⟨U, hU, hUGood⟩ := p.mem_toFilter_iff.mp hNear
  let B := B₀ ∩ U
  have hB := p.large_inter hB₀ hU
  have hBC : B ⊆ C := inter_subset_left.trans hB₀C
  have hBDef := p.large_definable hB
  have hBc (t : Rn m) (ht : t ∈ B) : IsCompact (coordinateFiber t A) := (hUGood ht.2).1
  obtain ⟨t₀, ht₀⟩ := p.large_nonempty hB
  have hStable (t : Rn m) (ht : t ∈ B) (s r : SimplexFace K) (h : r.val ⊆ s.val) (i : Fin (E.size s)) :
      (E.fiber (hBC ht)).restrictionIndex h i = (E.fiber (hBC ht₀)).restrictionIndex h i :=
    (hI t ht.1 s r h i).trans (hI t₀ ht₀.1 s r h i).symm
  let R := E.conicCells hBC hBDef hK ht₀ hStable
  letI : Finite (SimplexFace K) := hK.to_subtype
  letI : Finite E.Prism := inferInstanceAs (Finite (Σ s : SimplexFace K, StackSlot (E.size s)))
  let A' := familyBaseFiberPreimage B K.space φ A
  let Y' (i : ι) := familyBaseFiberPreimage B K.space φ (Y i)
  have hSub' (i : ι) : Y' i ⊆ A' := fun _ h => ⟨h.1, h.2.1, hSub i h.2.2⟩
  have hCover (Z : Set (Rn (m + (n + 1)))) (hZ : Z ∈ targets) (hZA : Z ⊆ A)
      (v : Rn m × Rn (n + 1)) (hv : v ∈ familyBaseFiberPreimage B K.space φ Z) :
      ∃ i, v ∈ R.targetOpen i ∧ R.targetOpen i ⊆ familyBaseFiberPreimage B K.space φ Z := by
    have hvA : v ∈ A' := ⟨hv.1, hv.2.1, hZA hv.2.2⟩
    obtain ⟨i, hi⟩ := exists_openPrismFamily_of_mem_pullback E hBC hK hBc
      (fun t ht => hFront t (hBC ht)) hvA
    exact ⟨i, hi, D.openPrismFamily_subset_of_meets_target E hBC b hMap hSize hCut hZ i hi hv⟩
  have hACl (t : Rn m) (ht : t ∈ B) : IsClosed (familySlice A' t) := by
    change IsClosed (familySlice (familyBaseFiberPreimage B K.space φ A) t)
    rw [familySlice_familyBaseFiberPreimage ht]
    exact (isCompact_baseFiberPreimage hKCompact (hBc t ht) (hφCont t (hBC ht))).isClosed
  have hCl (i : E.Prism) (t : Rn m) (ht : t ∈ B) :
      closure (familySlice (R.targetOpen i) t) = familySlice (R.target i) t := by
    change closure (familySlice (E.openPrismFamily hBC i) t) = familySlice (E.closedPrismFamily hBC i) t
    rw [E.slice_openPrismFamily hBC ht, E.slice_closedPrismFamily hBC ht]
    exact StackPrism.closure_encodedOpen (E.fiber (hBC ht)).actualHeights i
  obtain ⟨M, G, hM, hMComp, hMSub, hG, f, hfc, hfb, hProj, hfComp⟩ :=
    R.exists_compatibleFamilyModel_with_model_subset hBDef hACl hCl
      hSub' (hCover A hAmem Subset.rfl) (fun i => hCover (Y i) (hYmem i) (hSub i))
  have hφ' : S.DefinableMap (B ×ˢ K.space) φ := by
    have hSub : B ×ˢ K.space ⊆ C ×ˢ K.space := fun _ h => ⟨hBC h.1, h.2⟩
    exact S.definable_restrict hSub (S.definable_prod hBDef hKDef) hφ
  let L := S.familyBaseLift hBDef hKDef hφ' hA
  let T := L.comp f
  have hLBij (t : Rn m) (ht : t ∈ B) :
      BijOn (fun z => liftBaseMap (fun x => φ (t, x)) z) (familySlice A' t) (coordinateFiber t A) := by
    change BijOn _ (familySlice (familyBaseFiberPreimage B K.space φ A) t) _
    rw [familySlice_familyBaseFiberPreimage ht]
    apply bijOn_liftBaseMap_baseFiberPreimage (hφBij t (hBC ht))
    rw [coordinateFiber_prefixProjection_last]
    exact (hUGood ht.2).2
  have hTCont (t : Rn m) (ht : t ∈ B) : ContinuousOn (fun u => T.toFun (t, u)) M := by
    have hLCont := continuousOn_liftBaseMap (B := coordinateFiber t A) (hφCont t (hBC ht))
    have hLCont' : ContinuousOn (fun u => liftBaseMap (fun x => φ (t, x)) u) (familySlice A' t) := by
      change ContinuousOn _ (familySlice (familyBaseFiberPreimage B K.space φ A) t)
      rw [familySlice_familyBaseFiberPreimage ht]
      exact hLCont
    exact hLCont'.comp (hfc t ht) (hfb t ht).mapsTo
  have hMProj : MapsTo (prefixLinearMap n) M K.space := by
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hMSub hu)
    change u ∈ StackPrism.encodedClosed ((E.fiber (hBC ht₀)).modelHeights hK) i at hi
    obtain ⟨w, hw, rfl⟩ := hi
    rw [prefixLinearMap_appendReal]
    exact i.1.hull_subset_space hw.1
  refine ⟨B, hB, hBC, M, G, hM, hMComp, hMProj, hG, T, hTCont,
    fun t ht => (hLBij t ht).comp (hfb t ht), ?_, ?_⟩
  · intro t ht u hu
    have he := hProj (t, u) ⟨ht, hu⟩
    change prefixLinearMap n (f.toFun (t, u)) = prefixLinearMap n u at he
    change prefixLinearMap n (liftBaseMap (fun x => φ (t, x)) (f.toFun (t, u))) = _
    rw [prefixLinearMap_liftBaseMap, he]
  · intro i t ht u hu
    have hDom : (t, u) ∈ B ×ˢ M := ⟨ht, hu⟩
    have hIn := f.mapsInto (t, u) hDom
    let z := f.toFun (t, u)
    have hproj : (splitAtEquiv n 1 z).1 ∈ K.space := hIn.2.1
    have hLift : (t, z) ∈ Y' i ↔ (t, T.toFun (t, u)) ∈ coordinateFamily (Y i) := by
      rw [mem_familyBaseFiberPreimage_iff]
      simp only [ht, hproj, true_and, coordinateFamily, mem_setOf_eq, T, L, DefinableFamilyMap.comp,
        OMinStructure.familyBaseLift, z]
    exact hLift.symm.trans (hfComp i (t, u) hDom)

end LeanOMIN.FrontierStackDecomposition
