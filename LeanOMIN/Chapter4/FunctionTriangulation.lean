import LeanOMIN.Chapter4.ProjectedTriangulation

open Set Function Geometry

namespace LeanOMIN

/-- A triangulation of a real-valued definable function by a complex with one
extra coordinate. On the model space the function is first-coordinate
evaluation. -/
structure DefinableFunctionTriangulation (S : OMinStructure) {n : ℕ}
    (X : Set (Rn n)) (f : Rn n → ℝ) (sets : List (Set (Rn n))) where
  complex : SimplicialComplex ℝ (Rn (1 + n))
  finite_faces : complex.faces.Finite
  rational_tail : ∀ x ∈ complex.vertices, HasRationalTail x
  map : Rn (1 + n) → Rn n
  map_definable : S.DefinableMap complex.space map
  map_continuous : ContinuousOn map complex.space
  map_bijective : BijOn map complex.space X
  coordinate_eq : EqOn (f ∘ map) (fun z => z 0) complex.space
  adapted : ∀ B ∈ sets, ∃ faces ⊆ complex.faces,
    B = ⋃ s ∈ faces, map '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn (1 + n))))

namespace DefinableFunctionTriangulation

variable {S : OMinStructure} {n : ℕ} {X : Set (Rn n)} {f : Rn n → ℝ} {sets : List (Set (Rn n))}
  (T : DefinableFunctionTriangulation S X f sets)

theorem isCompact_space : IsCompact T.complex.space :=
  T.finite_faces.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

/-- The chart is a homeomorphism of its compact model onto the target. -/
noncomputable def homeomorph : T.complex.space ≃ₜ X := by
  let g := T.map_bijective.mapsTo.restrict T.map T.complex.space X
  letI : CompactSpace T.complex.space := isCompact_iff_compactSpace.mp T.isCompact_space
  exact IsHomeomorph.homeomorph g
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨T.map_continuous.mapsToRestrict T.map_bijective.mapsTo, T.map_bijective.bijective⟩)

/-- The pullback of the function agrees with an affine map on each closed simplex. -/
theorem affineOn_face {s : Finset (Rn (1 + n))} (hs : s ∈ T.complex.faces) :
    ∃ a : Rn (1 + n) →ᵃ[ℝ] ℝ, EqOn (f ∘ T.map) a (convexHull ℝ (s : Set (Rn (1 + n)))) := by
  let a : Rn (1 + n) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin (1 + n))
  exact ⟨a.toAffineMap, T.coordinate_eq.mono (T.complex.convexHull_subset_space hs)⟩

end DefinableFunctionTriangulation

/-- Coste, Theorem 4.5 in its compact form. Triangulate the graph over the
first coordinate and project its chart back to the original domain. -/
theorem OMinStructure.exists_definableFunctionTriangulation_of_isCompact (S : OMinStructure)
    {n : ℕ} {X : Set (Rn n)} (hX : S.Definable X) (hCompact : IsCompact X) {f : Rn n → ℝ}
    (hf : S.DefinableMap X f) (hfc : ContinuousOn f X) (sets : List (Set (Rn n)))
    (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ X) :
    Nonempty (DefinableFunctionTriangulation S X f sets) := by
  let g (x : Rn n) := Fin.append (scalarToRn1 (f x)) x
  let p (z : Rn (1 + n)) := (splitAtEquiv 1 n z).2
  let A := g '' X
  let targets := sets.map (fun B => g '' B)
  have hg : S.DefinableMap X g :=
    definableMap_append (S.definableMap_scalarToRn1_iff.mpr hf)
      (S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) hX)
  have hgc : ContinuousOn g X := by
    have hs : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
    exact (Fin.appendHomeomorph 1 n).continuous.comp_continuousOn
      ((hs.comp_continuousOn hfc).prodMk continuousOn_id)
  have hA : S.Definable A := S.definable_image hg
  have hAC : IsCompact A := hCompact.image_of_continuousOn hgc
  have hDefTargets : ∀ B ∈ targets, S.Definable B ∧ B ⊆ A := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    obtain ⟨hCD, hCX⟩ := hSets C hC
    exact ⟨S.definable_image (S.definable_restrict hCX hCD hg), image_mono hCX⟩
  obtain ⟨T, hFirst⟩ := S.hasFirstCoordinateTriangulation n hA hAC targets hDefTargets
  have hp : S.DefinableMap A p := S.definableMap_coordinateEmbedding (Fin.natAddEmb 1) hA
  have hpc : Continuous p := (Fin.appendHomeomorph 1 n).symm.continuous.snd
  have hpg (x : Rn n) : p (g x) = x := by simp only [p, g, splitAtEquiv_fin_append]
  have hg0 (x : Rn n) : g x 0 = f x := by
    change Fin.append (scalarToRn1 (f x)) x (Fin.castAdd n (0 : Fin 1)) = f x
    rw [Fin.append_left]
    rfl
  have hBij : BijOn p A X := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hpg]
    · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ he
      rw [hpg, hpg] at he
      rw [he]
    · intro x hx
      exact ⟨g x, mem_image_of_mem _ hx, hpg x⟩
  refine ⟨{
    complex := T.complex
    finite_faces := T.finite_faces
    rational_tail := T.vertices_satisfy
    map := p ∘ T.map
    map_definable := S.definable_comp T.map_definable hp T.map_bijective.mapsTo
    map_continuous := hpc.comp_continuousOn T.map_continuous
    map_bijective := hBij.comp T.map_bijective
    coordinate_eq := ?_
    adapted := ?_ }⟩
  · intro z hz
    obtain ⟨x, _, hx⟩ := T.map_bijective.mapsTo hz
    change f (p (T.map z)) = z 0
    rw [← hx, hpg, ← hg0, hx]
    exact hFirst hz
  · intro B hB
    obtain ⟨F, hF, he⟩ := T.adapted (g '' B) (List.mem_map_of_mem hB)
    have hImage : p '' (g '' B) = B := by
      rw [image_image]
      simp only [hpg, image_id']
    refine ⟨F, hF, ?_⟩
    rw [← hImage, he]
    simp only [image_iUnion, image_image, Function.comp_def]

/-- Coste, Theorem 4.5. A continuous definable real-valued function on a closed
bounded definable domain has a triangulation on which it is affine on every
simplex, compatible with any prescribed finite list of definable subsets. -/
theorem OMinStructure.exists_definableFunctionTriangulation (S : OMinStructure)
    {n : ℕ} {X : Set (Rn n)} (hX : S.Definable X) (hClosed : IsClosed X) (hBound : Bornology.IsBounded X)
    {f : Rn n → ℝ} (hf : S.DefinableMap X f) (hfc : ContinuousOn f X) (sets : List (Set (Rn n)))
    (hSets : ∀ B ∈ sets, S.Definable B) (hSub : ∀ B ∈ sets, B ⊆ X) :
    Nonempty (DefinableFunctionTriangulation S X f sets) :=
  S.exists_definableFunctionTriangulation_of_isCompact hX
    (Metric.isCompact_of_isClosed_isBounded hClosed hBound) hf hfc sets
    (fun B hB => ⟨hSets B hB, hSub B hB⟩)

end LeanOMIN
