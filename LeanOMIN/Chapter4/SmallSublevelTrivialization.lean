import LeanOMIN.Chapter4.FunctionTriangulation
import LeanOMIN.Chapter5.SimplexHeightTrivialization

open Set Function Geometry

namespace LeanOMIN

private theorem exists_vertexHeightGap_above {n : ℕ} (K : SimplicialComplex ℝ (Rn n))
    (hFinite : K.faces.Finite) (L : Rn n →ₗ[ℝ] ℝ) (a : ℝ) :
    ∃ b > a, ∀ v ∈ K.vertices, L v ≤ a ∨ b ≤ L v := by
  have hK : K.vertices.Finite := by
    rw [K.vertices_eq]
    exact hFinite.biUnion fun s _ => s.finite_toSet
  let H := insert (a + 1) ((L '' K.vertices) ∩ Ioi a)
  have hH : H.Finite := ((hK.image L).subset inter_subset_left).insert (a + 1)
  obtain ⟨b, hb, hMin⟩ := H.exists_min_image id hH ⟨a + 1, mem_insert _ _⟩
  refine ⟨b, ?_, ?_⟩
  · rcases mem_insert_iff.mp hb with rfl | hb'
    · exact lt_add_one a
    · exact hb'.2
  · intro v hv
    rcases le_or_gt (L v) a with hv' | hv'
    · exact Or.inl hv'
    · exact Or.inr (hMin _ (mem_insert_of_mem _ ⟨mem_image_of_mem L hv, hv'⟩))

/-- A continuous definable scalar map on a compact domain has a continuous
parametrization of sufficiently small bands to the right of any level, fixing
the reference level and giving a homeomorphism above the lower endpoint. -/
theorem OMinStructure.exists_definable_smallBandTrivialization (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (hCompact : IsCompact A) {f : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hfc : ContinuousOn f A) (a : ℝ) :
    ∃ c > a, let F := {x ∈ A | f x = c}
      ∃ h : Rn n × ℝ → Rn n, S.DefinableMap (F ×ˢ Icc a c) h ∧ ContinuousOn h (F ×ˢ Icc a c) ∧
        MapsTo h (F ×ˢ Icc a c) {x ∈ A | f x ∈ Icc a c} ∧
        (∀ p ∈ F ×ˢ Icc a c, f (h p) = p.2) ∧ (∀ x ∈ F, h (x, c) = x) ∧
        ∃ e : DefinableHomeomorph S (F ×ˢ Ioc a c) {x ∈ A | f x ∈ Ioc a c},
          EqOn h e.forward (F ×ˢ Ioc a c) := by
  obtain ⟨T⟩ := S.exists_definableFunctionTriangulation_of_isCompact hA hCompact hf hfc [] (by simp)
  let K := T.complex
  let L : Rn (1 + n) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin (1 + n))
  obtain ⟨b, hab, hGap⟩ := exists_vertexHeightGap_above K T.finite_faces L a
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hLdef : S.DefinableMap (univ : Set (Rn (1 + n))) L := S.definableCoordinateEval 0
  obtain ⟨h, hd, hCont, hMaps, hValue, hFix, eModel, heModel⟩ :=
    S.exists_definable_simplexHeightExtension K T.finite_faces L hLdef (continuous_apply 0) hc hGap
  let F := {x ∈ A | f x = c}
  let M := simplexHeightSlice K L c
  let E : DefinableHomeomorph S K.space A := DefinableHomeomorph.of_invFunOn T.map_bijective T.map_definable
    (S.definableMap_invFunOn T.map_definable T.map_bijective) T.map_continuous
    (continuousOn_invFunOn_of_compact_bijOn T.isCompact_space T.map_continuous T.map_bijective)
  have hHeight (z : Rn (1 + n)) (hz : z ∈ K.space) : f (T.map z) = L z := T.coordinate_eq hz
  have hL' : S.DefinableMap K.space L := S.definable_restrict (subset_univ K.space) E.definable_source hLdef
  have hM : S.Definable M := S.definable_eq_of_definableMaps hL' (S.definable_const K.space c E.definable_source)
  have hF : S.Definable F := S.definable_eq_of_definableMaps hf (S.definable_const A c hA)
  let eF : DefinableHomeomorph S M F := E.restrict (fun _ hz => hz.1) (fun _ hz => hz.1) hM hF (fun z hz => by
    change (T.map z ∈ A ∧ f (T.map z) = c) ↔ z ∈ K.space ∧ L z = c
    rw [hHeight z hz]
    exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨T.map_bijective.mapsTo hz, h.2⟩⟩)
  have hClosed : DefinableSetOf S.Definable (Icc a c) := S.definableIcc a c
  have hOpen : DefinableSetOf S.Definable (Ioc a c) := by
    have ha : DefinableSetOf S.Definable ({a} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc a a
    rw [← Icc_diff_left, diff_eq]
    exact S.definable_inter hClosed (S.definable_compl ha)
  let pClosed := eF.symm.prod (DefinableHomeomorph.refl hClosed)
  let pOpen := eF.symm.prod (DefinableHomeomorph.refl hOpen)
  let eB : DefinableHomeomorph S (simplexHeightBand K L (Ioc a c)) {x ∈ A | f x ∈ Ioc a c} :=
    E.restrict (fun _ hz => hz.1) (fun _ hz => hz.1) (S.definable_preimageOn hL' hOpen)
      (S.definable_preimageOn hf hOpen) (fun z hz => by
        change (T.map z ∈ A ∧ f (T.map z) ∈ Ioc a c) ↔ z ∈ K.space ∧ L z ∈ Ioc a c
        rw [hHeight z hz]
        exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨T.map_bijective.mapsTo hz, h.2⟩⟩)
  let g := T.map ∘ h ∘ pClosed.forward
  let e := (pOpen.trans eModel).trans eB
  have hgK : MapsTo (h ∘ pClosed.forward) (F ×ˢ Icc a c) K.space :=
    fun _ hp => (hMaps (pClosed.maps_forward hp)).1
  have hgD : S.DefinableMap (F ×ˢ Icc a c) g :=
    S.definable_comp (S.definable_comp pClosed.definable_forward hd pClosed.maps_forward) T.map_definable hgK
  have hgC : ContinuousOn g (F ×ˢ Icc a c) :=
    T.map_continuous.comp (hCont.comp pClosed.continuous_forward pClosed.maps_forward) hgK
  have hGHeight (p : Rn n × ℝ) (hp : p ∈ F ×ˢ Icc a c) : f (g p) = p.2 :=
    (hHeight _ (hgK hp)).trans (hValue _ (pClosed.maps_forward hp))
  refine ⟨c, hc.1, g, hgD, hgC, ?_, hGHeight, ?_, e, ?_⟩
  · intro p hp
    refine ⟨T.map_bijective.mapsTo (hgK hp), ?_⟩
    change f (g p) ∈ Icc a c
    rw [hGHeight p hp]
    exact hp.2
  · intro x hx
    change T.map (h (eF.inverse x, c)) = x
    rw [hFix _ (eF.maps_inverse hx)]
    exact eF.invOn.2 hx
  · intro p hp
    change T.map (h (pClosed.forward p)) = T.map (eModel.forward (pOpen.forward p))
    exact congrArg T.map (heModel (pOpen.maps_forward hp))

/-- Coste, Exercise 4.11. The small positive levels are a product, with a
continuous definable extension to the zero level. -/
theorem OMinStructure.exists_definable_smallSublevelTrivialization (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (hCompact : IsCompact A) {f : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hfc : ContinuousOn f A) :
    ∃ c > 0, let F := {x ∈ A | f x = c}
      ∃ h : Rn n × ℝ → Rn n, S.DefinableMap (F ×ˢ Icc 0 c) h ∧ ContinuousOn h (F ×ˢ Icc 0 c) ∧
        MapsTo h (F ×ˢ Icc 0 c) {x ∈ A | f x ∈ Icc 0 c} ∧
        (∀ p ∈ F ×ˢ Icc 0 c, f (h p) = p.2) ∧ (∀ x ∈ F, h (x, c) = x) ∧
        ∃ e : DefinableHomeomorph S (F ×ˢ Ioc 0 c) {x ∈ A | f x ∈ Ioc 0 c},
          EqOn h e.forward (F ×ˢ Ioc 0 c) :=
  S.exists_definable_smallBandTrivialization hA hCompact hf hfc 0

end LeanOMIN
