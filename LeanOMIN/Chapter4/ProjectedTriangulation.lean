import LeanOMIN.Chapter4.ParameterizedShear
import LeanOMIN.Chapter4.LineTriangulation

open Set Function Geometry

namespace LeanOMIN

/-- Rationality of all coordinates after the initial real parameter. -/
def HasRationalTail {n : ℕ} (x : Rn (1 + n)) : Prop :=
  ∀ i : Fin n, ∃ q : ℚ, (q : ℝ) = x (Fin.natAdd 1 i)

private theorem hasRationalTail_appendReal_centroid {n : ℕ}
    {K : SimplicialComplex ℝ (Rn (1 + n))} (hRat : ∀ x ∈ K.vertices, HasRationalTail x)
    (s : SimplexFace K) (q : ℚ) :
    HasRationalTail (n := n + 1) (appendRealLinearEquiv (1 + n) (s.centroid, (q : ℝ))) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hj : Fin.natAdd 1 (Fin.castAdd 1 j) = Fin.castAdd 1 (Fin.natAdd 1 j) := by
      apply Fin.ext
      rfl
    rw [hj, appendRealLinearEquiv_apply, Fin.append_left]
    exact s.centroid_rational_coord _ (fun x hx => hRat x hx j)
  · intro j
    have hj : Fin.natAdd 1 (Fin.natAdd n j) = Fin.natAdd (1 + n) j := by
      apply Fin.ext
      simp only [Fin.val_natAdd, Nat.add_assoc]
    refine ⟨q, ?_⟩
    rw [hj, appendRealLinearEquiv_apply, Fin.append_right]
    rfl

private theorem prefixLinearMap_first {n : ℕ} (z : Rn ((1 + n) + 1)) :
    prefixLinearMap (1 + n) z 0 = z 0 := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendRealLinearEquiv (1 + n)).surjective z
  rw [prefixLinearMap_appendReal, appendRealLinearEquiv_apply]
  change x (0 : Fin (1 + n)) = Fin.append x (scalarToRn1 t) (Fin.castAdd 1 (0 : Fin (1 + n)))
  rw [Fin.append_left]

/-- Coste 4.6 in a fixed number of coordinates after the parameter. -/
def OMinStructure.HasFirstCoordinateTriangulation (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ ⦃A : Set (Rn (1 + n))⦄, S.Definable A → IsCompact A →
    ∀ sets : List (Set (Rn (1 + n))), (∀ B ∈ sets, S.Definable B ∧ B ⊆ A) →
      ∃ T : DefinableTriangulation S A sets HasRationalTail,
        EqOn (fun z => T.map z 0) (fun z => z 0) T.complex.space

private theorem OMinStructure.hasFirstCoordinateTriangulation_zero (S : OMinStructure) :
    S.HasFirstCoordinateTriangulation 0 := by
  intro A hA hCompact sets hSets
  have hRat (x : Rn (1 + 0)) : HasRationalTail x := fun i => Fin.elim0 i
  obtain ⟨T, he⟩ := S.exists_definableTriangulation_one_identity hA hCompact sets
    (fun B hB => (hSets B hB).1) (fun B hB => (hSets B hB).2) (HasRationalTail (n := 0)) hRat
  refine ⟨T, ?_⟩
  rw [he]
  exact fun _ _ => rfl

/-- The first coordinate of the triangulation agrees with the parameter of
the target after a change of parameter from the specified class. -/
def OMinStructure.HasTriangulationOverLine (S : OMinStructure) {n : ℕ}
    (vertexCondition : Rn (1 + n) → Prop) {ρ : Type*} (parameter : ρ → ℝ → ℝ)
    (allowed : ρ → Prop) : Prop :=
  ∀ ⦃A : Set (Rn (1 + n))⦄, S.Definable A → IsCompact A →
    ∀ sets : List (Set (Rn (1 + n))), (∀ B ∈ sets, S.Definable B ∧ B ⊆ A) →
      ∃ τ : ρ, allowed τ ∧ ∃ T : DefinableTriangulation S A sets vertexCondition,
        EqOn (fun z => parameter τ (T.map z 0)) (fun z => z 0) T.complex.space

/-- Lifting a triangulation leaves its parameter change unchanged. The new
vertex condition needs only to hold at rational heights above base centroids. -/
theorem OMinStructure.hasTriangulationOverLine_succ (S : OMinStructure) {n : ℕ}
    {baseVertices : Rn (1 + n) → Prop} {vertexCondition : Rn (1 + (n + 1)) → Prop}
    {ρ : Type*} (parameter : ρ → ℝ → ℝ) (allowed : ρ → Prop)
    (hInd : S.HasTriangulationOverLine baseVertices parameter allowed)
    (hCenters : ∀ {K : SimplicialComplex ℝ (Rn (1 + n))},
      (∀ x ∈ K.vertices, baseVertices x) → ∀ (s : SimplexFace K) (q : ℚ),
        vertexCondition (appendRealLinearEquiv (1 + n) (s.centroid, (q : ℝ)))) :
    S.HasTriangulationOverLine (n := n + 1) vertexCondition parameter allowed := by
  intro A hA hCompact sets hSets
  obtain ⟨p, F, hF, hFCompact, hFinite, hFront, hProj, ⟨D⟩⟩ :=
    S.exists_parameterShearedFrontierStacks hA hCompact sets hSets
  let e := parameterPolynomialShear 1 p
  let A' := e '' A
  let sets' := sets.map (fun B => e '' B)
  have he : S.DefinableMap univ e := S.definableMap_parameterPolynomialShear 1 p
  have hA' : S.Definable A' :=
    S.definable_image (S.definable_restrict (subset_univ A) hA he)
  have hCompact' : IsCompact A' := hCompact.image e.continuous
  have hSub' : ∀ B ∈ sets', B ⊆ A' := by
    intro B hB
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
    exact image_mono (hSets X hX).2
  obtain ⟨τ, hτ, T, hFirst⟩ := hInd (S.definable_projection hF) (isCompact_prefixProjection hFCompact)
    D.supportedBaseCarriers (fun B hB => D.supportedBaseCarriers_definable_subset hB)
  have hFront' : fiberFrontier A' ⊆ F := hFront A' (List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨U, hUProj, hUBase⟩ := D.exists_liftedTriangulation_preservingProjection
    hA' hCompact' sets' hSub' hFront' hFCompact hFinite hProj T vertexCondition
    (hCenters T.vertices_satisfy)
  have hUFirst (z : Rn (1 + (n + 1))) (hz : z ∈ U.complex.space) :
      parameter τ (U.map z 0) = z 0 := by
    calc
      parameter τ (U.map z 0) = parameter τ (prefixLinearMap (1 + n) (U.map z) 0) :=
        congrArg (parameter τ) (prefixLinearMap_first (U.map z)).symm
      _ = parameter τ (T.map (prefixLinearMap (1 + n) z) 0) :=
        congrArg (fun x : Rn (1 + n) => parameter τ (x 0)) (hUProj hz)
      _ = prefixLinearMap (1 + n) z 0 := hFirst (hUBase hz)
      _ = z 0 := prefixLinearMap_first z
  have heInv : S.DefinableMap A' e.symm :=
    S.definable_restrict (subset_univ A') hA' (S.definableMap_parameterPolynomialShear_symm 1 p)
  have hImage (B : Set (Rn (1 + (n + 1)))) : e.symm '' (e '' B) = B := by
    rw [image_image]
    simp only [Homeomorph.symm_apply_apply, image_id']
  have hBij : BijOn e.symm A' A :=
    ⟨fun _ h => hImage A ▸ mem_image_of_mem _ h, e.symm.injective.injOn, fun _ h => (hImage A).symm ▸ h⟩
  have hSets' : ∀ B ∈ sets, ∃ X ∈ sets', B = e.symm '' X :=
    fun B hB => ⟨e '' B, List.mem_map_of_mem hB, (hImage B).symm⟩
  obtain ⟨V, hVComplex, hVMap⟩ := U.transport_with_map heInv e.symm.continuous.continuousOn hBij hSets'
  refine ⟨τ, hτ, V, ?_⟩
  intro z hz
  rw [hVComplex] at hz
  change parameter τ (V.map z 0) = z 0
  rw [hVMap]
  exact (congrArg (parameter τ) (parameterPolynomialShear_symm_first p (U.map z))).trans (hUFirst z hz)

private theorem OMinStructure.hasFirstCoordinateTriangulation_succ (S : OMinStructure) {n : ℕ}
    (hInd : S.HasFirstCoordinateTriangulation n) : S.HasFirstCoordinateTriangulation (n + 1) := by
  have hInd' : S.HasTriangulationOverLine (HasRationalTail (n := n))
      (fun _ : Unit => id) (fun _ => True) := by
    intro A hA hCompact sets hSets
    obtain ⟨T, hFirst⟩ := hInd hA hCompact sets hSets
    exact ⟨(), trivial, T, hFirst⟩
  intro A hA hCompact sets hSets
  have hRes := S.hasTriangulationOverLine_succ (vertexCondition := HasRationalTail (n := n + 1))
    (fun _ : Unit => id) (fun _ => True) hInd'
    (fun hRat s q => hasRationalTail_appendReal_centroid hRat s q)
  obtain ⟨_, _, T, hFirst⟩ := hRes hA hCompact sets hSets
  exact ⟨T, hFirst⟩

/-- Projection-preserving triangulation over a real parameter in all dimensions. -/
theorem OMinStructure.hasFirstCoordinateTriangulation (S : OMinStructure) (n : ℕ) :
    S.HasFirstCoordinateTriangulation n := by
  induction n with
  | zero => exact S.hasFirstCoordinateTriangulation_zero
  | succ n ih => exact S.hasFirstCoordinateTriangulation_succ ih

/-- Coste, Proposition 4.6. A closed bounded family over a line admits a
definable triangulation with rational nonparameter coordinates, preserving
the first coordinate exactly. -/
theorem OMinStructure.exists_firstCoordinateTriangulation (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (1 + n))} (hA : S.Definable A) (hClosed : IsClosed A) (hBound : Bornology.IsBounded A)
    (sets : List (Set (Rn (1 + n)))) (hSets : ∀ B ∈ sets, S.Definable B) (hSub : ∀ B ∈ sets, B ⊆ A) :
    ∃ T : DefinableTriangulation S A sets HasRationalTail,
      EqOn (fun z => T.map z 0) (fun z => z 0) T.complex.space :=
  S.hasFirstCoordinateTriangulation n hA (Metric.isCompact_of_isClosed_isBounded hClosed hBound)
    sets (fun B hB => ⟨hSets B hB, hSub B hB⟩)

end LeanOMIN
