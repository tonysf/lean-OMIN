import LeanOMIN.Chapter4.ProjectedTriangulation
import LeanOMIN.Chapter5.SimplexHeightTrivialization
import LeanOMIN.Chapter5.DefinableHomeomorph

open Set Function Geometry

namespace LeanOMIN

/-- The subfamily whose first coordinate lies in the prescribed parameter set. -/
def lineParameterRestriction {n : ℕ} (A : Set (Rn (1 + n))) (J : Set ℝ) : Set (Rn (1 + n)) :=
  {z ∈ A | z 0 ∈ J}

/-- The parameter fiber as a subset of the full ambient space. -/
abbrev lineParameterFiber {n : ℕ} (A : Set (Rn (1 + n))) (t : ℝ) : Set (Rn (1 + n)) :=
  lineParameterRestriction A {t}

/-- The full cylinder over a subset of the first coordinate. -/
abbrev lineParameterCylinder (n : ℕ) (J : Set ℝ) : Set (Rn (1 + n)) :=
  lineParameterRestriction univ J

theorem OMinStructure.definable_lineParameterRestriction (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} {J : Set ℝ} (hA : S.Definable A) (hJ : DefinableSetOf S.Definable J) :
    S.Definable (lineParameterRestriction A J) :=
  S.definable_preimageOn
    (S.definable_restrict (subset_univ A) hA (S.definableCoordinateEval (0 : Fin (1 + n)))) hJ

theorem OMinStructure.definable_lineParameterFiber (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} (hA : S.Definable A) (t : ℝ) : S.Definable (lineParameterFiber A t) :=
  S.definable_lineParameterRestriction hA (by simpa only [Icc_self] using S.definableIcc t t)

namespace DefinableTriangulation

variable {S : OMinStructure} {n : ℕ} {A : Set (Rn n)} {sets : List (Set (Rn n))}
  {vertexCondition : Rn n → Prop}

/-- The continuous bijection of a triangulation, with its definable inverse. -/
noncomputable def toDefinableHomeomorph (T : DefinableTriangulation S A sets vertexCondition) :
    DefinableHomeomorph S T.complex.space A :=
  DefinableHomeomorph.of_invFunOn T.map_bijective T.map_definable
    (S.definableMap_invFunOn T.map_definable T.map_bijective) T.map_continuous
    (continuousOn_invFunOn_of_compact_bijOn T.isCompact_space T.map_continuous T.map_bijective)

private theorem mem_adapted_image_iff (T : DefinableTriangulation S A sets vertexCondition)
    {X : Set (Rn n)} {faces : Set (Finset (Rn n))} (hSub : faces ⊆ T.complex.faces)
    (hX : X = ⋃ s ∈ faces, T.map '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))))
    {z : Rn n} (hz : z ∈ T.complex.space) :
    T.map z ∈ X ↔ ∃ s ∈ faces, z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n))) := by
  rw [hX, mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hsF, w, hw, hEq⟩ := mem_iUnion.mp hs
    have hwK := T.complex.convexHull_subset_space (hSub hsF) (intrinsicInterior_subset hw)
    obtain rfl := T.map_bijective.injOn hwK hz hEq
    exact ⟨s, hsF, hw⟩
  · rintro ⟨s, hsF, hzs⟩
    exact ⟨s, mem_iUnion.mpr ⟨hsF, z, hzs, rfl⟩⟩

end DefinableTriangulation

/-- Transfer a simplicial height trivialization through a projection-preserving
triangulation, keeping all adapted subsets compatible. -/
theorem DefinableTriangulation.exists_lineParameterTrivialization {S : OMinStructure} {n : ℕ}
    {A : Set (Rn (1 + n))} {sets : List (Set (Rn (1 + n)))}
    {vertexCondition : Rn (1 + n) → Prop}
    (T : DefinableTriangulation S A sets vertexCondition)
    (hFirst : EqOn (fun z => T.map z 0) (fun z => z 0) T.complex.space)
    {a b c : ℝ} (hc : c ∈ Ioo a b) (hGap : ∀ z ∈ T.complex.vertices, z 0 ≤ a ∨ b ≤ z 0) :
    ∃ e : DefinableHomeomorph S (lineParameterFiber A c ×ˢ Ioo a b)
        (lineParameterRestriction A (Ioo a b)),
      (∀ p ∈ lineParameterFiber A c ×ˢ Ioo a b, e.forward p 0 = p.2) ∧
      ∀ X ∈ sets, ∀ p ∈ lineParameterFiber A c ×ˢ Ioo a b, e.forward p ∈ X ↔ p.1 ∈ X := by
  let L : Rn (1 + n) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin (1 + n))
  let K := T.complex
  let J := Ioo a b
  let D := lineParameterFiber A c ×ˢ J
  let E := T.toDefinableHomeomorph
  have hFirst' (z : Rn (1 + n)) (hz : z ∈ K.space) : T.map z 0 = z 0 := hFirst hz
  have hJ : DefinableSetOf S.Definable J := S.definableIoo a b
  have hFiber : S.Definable (lineParameterFiber K.space c) := S.definable_lineParameterFiber E.definable_source c
  have hBand : S.Definable (lineParameterRestriction K.space J) :=
    S.definable_lineParameterRestriction E.definable_source hJ
  have hAFiber : S.Definable (lineParameterFiber A c) := S.definable_lineParameterFiber E.definable_target c
  have hABand : S.Definable (lineParameterRestriction A J) :=
    S.definable_lineParameterRestriction E.definable_target hJ
  have hRestrict (I : Set ℝ) (z : Rn (1 + n)) (hz : z ∈ K.space) :
      E.forward z ∈ lineParameterRestriction A I ↔ z ∈ lineParameterRestriction K.space I := by
    change (T.map z ∈ A ∧ T.map z 0 ∈ I) ↔ z ∈ K.space ∧ z 0 ∈ I
    rw [hFirst' z hz]
    exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨T.map_bijective.mapsTo hz, h.2⟩⟩
  let eFiber : DefinableHomeomorph S (lineParameterFiber K.space c) (lineParameterFiber A c) :=
    E.restrict (fun _ hz => hz.1) (fun _ hz => hz.1) hFiber hAFiber (hRestrict {c})
  let eBand : DefinableHomeomorph S (lineParameterRestriction K.space J) (lineParameterRestriction A J) :=
    E.restrict (fun _ hz => hz.1) (fun _ hz => hz.1) hBand hABand (hRestrict J)
  obtain ⟨f, g, hfDef, hgDef, hfCont, hgCont, hBij, hInv, hHeight, hFaces⟩ :=
    S.exists_definable_simplexHeightTrivialization K T.finite_faces L
      (S.definableCoordinateEval 0) (continuous_apply 0) hc hGap
  have hSliceEq : simplexHeightSlice K L c = lineParameterFiber K.space c := by
    ext z
    simp only [simplexHeightSlice, lineParameterRestriction, mem_setOf_eq, mem_singleton_iff]
    rfl
  have hBandEq : simplexHeightBand K L (Ioo a b) = lineParameterRestriction K.space J := rfl
  simp only [hSliceEq, hBandEq] at hfDef hgDef hfCont hgCont hBij hInv hHeight hFaces
  have hgMaps : MapsTo g (lineParameterRestriction K.space J) (lineParameterFiber K.space c ×ˢ J) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hBij.surjOn hz
    rwa [hInv.1 hp]
  let e₀ : DefinableHomeomorph S (lineParameterFiber K.space c ×ˢ J) (lineParameterRestriction K.space J) :=
    ⟨f, g, hBij.mapsTo, hgMaps, hInv, hfDef, hgDef, hfCont, hgCont⟩
  let e₁ := eFiber.symm.prod (DefinableHomeomorph.refl hJ)
  let e := (e₁.trans e₀).trans eBand
  have hMap (p : Rn (1 + n) × ℝ) : e.forward p = T.map (f (e₁.forward p)) := rfl
  have hInput (p : Rn (1 + n) × ℝ) (hp : p ∈ D) : T.map (e₁.forward p).1 = p.1 :=
    eFiber.invOn.2 hp.1
  refine ⟨e, ?_, ?_⟩
  · intro p hp
    rw [hMap, hFirst' _ (hBij.mapsTo (e₁.maps_forward hp)).1]
    exact hHeight _ (e₁.maps_forward hp)
  · intro X hX p hp
    obtain ⟨faces, hSub, hUnion⟩ := T.adapted X hX
    have hInp := e₁.maps_forward hp
    have hOut := hBij.mapsTo hInp
    calc
      e.forward p ∈ X ↔ ∃ s ∈ faces, f (e₁.forward p) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn (1 + n)))) := by
        rw [hMap, T.mem_adapted_image_iff hSub hUnion hOut.1]
      _ ↔ ∃ s ∈ faces, (e₁.forward p).1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn (1 + n)))) := by
        constructor
        · rintro ⟨s, hs, hMem⟩
          exact ⟨s, hs, (hFaces ⟨s, hSub hs⟩ _ hInp).mp hMem⟩
        · rintro ⟨s, hs, hMem⟩
          exact ⟨s, hs, (hFaces ⟨s, hSub hs⟩ _ hInp).mpr hMem⟩
      _ ↔ p.1 ∈ X := by rw [← T.mem_adapted_image_iff hSub hUnion hInp.1.1, hInput p hp]

end LeanOMIN
