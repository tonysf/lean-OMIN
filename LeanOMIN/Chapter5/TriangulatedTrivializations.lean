import LeanOMIN.Chapter4.DefinableTriangulation
import LeanOMIN.Chapter4.TriangulationSections
import LeanOMIN.Chapter5.GenericTrivializations

/-!
# Real triangulations of constant models

If a closed bounded generic fiber has a real compatible trivialization on
a large base, its constant real model is compact and can be triangulated
using Chapter 4. The resulting triangulation extends to the generic fiber.
-/

open Set Filter Function Geometry
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableTriangulation

variable {S : OMinStructure} {n : ℕ} {A : Set (Rn n)} {sets : List (Set (Rn n))}
  {vertexCondition : Rn n → Prop}

/-- An adapted subset pulls back to the union of a finite set of open faces. -/
theorem exists_finset_openFaces_preimage (T : DefinableTriangulation S A sets vertexCondition)
    {B : Set (Rn n)} (hB : B ∈ sets) :
    ∃ I : Finset (SimplexFace T.complex), ∀ u ∈ T.complex.space,
      T.map u ∈ B ↔ u ∈ ⋃ s ∈ I, s.interior := by
  classical
  obtain ⟨U, hU, hAdapt⟩ := T.adapted B hB
  letI : Finite (SimplexFace T.complex) := T.finite_faces.to_subtype
  let I : Finset (SimplexFace T.complex) := (Set.toFinite {s : SimplexFace T.complex | s.val ∈ U}).toFinset
  have hI (s : SimplexFace T.complex) : s ∈ I ↔ s.val ∈ U := Set.Finite.mem_toFinset _
  refine ⟨I, fun u hu => ?_⟩
  rw [hAdapt, mem_iUnion₂, mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, v, hv, he⟩
    let face : SimplexFace T.complex := ⟨s, hU hs⟩
    have hvK : v ∈ T.complex.space := face.hull_subset_space (face.interior_subset_hull hv)
    exact ⟨face, (hI face).mpr hs, T.map_bijective.injOn hvK hu he ▸ hv⟩
  · rintro ⟨s, hs, hu⟩
    exact ⟨s.val, (hI s).mp hs, u, hu, rfl⟩

end DefinableTriangulation

namespace DefinableFamilyTrivialization

open DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {ι : Type*}
  {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

/-- Compose a compatible family chart with a fixed triangulation of its model. -/
theorem exists_trivialization_of_triangulated_model (T : DefinableFamilyTrivialization S X Y C)
    (hC : S.Definable C) {parts : List (Set (Rn n))} {vertexCondition : Rn n → Prop}
    (R : DefinableTriangulation S T.model parts vertexCondition)
    (hPartMem : ∀ i, T.modelParts i ∈ parts) :
    ∃ (I : ι → Finset (SimplexFace R.complex)) (T' : DefinableFamilyTrivialization S X Y C),
      T'.model = R.complex.space ∧ (∀ i, T'.modelParts i = ⋃ s ∈ I i, s.interior) ∧
      ∀ t u, T'.homeomorph.forward (t, u) = T.homeomorph.forward (t, R.map u) := by
  classical
  choose I hI using fun i : ι => R.exists_finset_openFaces_preimage (hPartMem i)
  let K := R.complex
  let G (i : ι) := ⋃ s ∈ I i, s.interior
  have hG (i : ι) : S.Definable (G i) :=
    S.definable_biUnion_finite (I i).finite_toSet fun s _ => s.definable_interior S
  have hSub (i : ι) : G i ⊆ K.space := by
    intro u hu
    obtain ⟨s, _, hS⟩ := mem_iUnion₂.mp hu
    exact s.hull_subset_space (s.interior_subset_hull hS)
  let Rhomeo : DefinableHomeomorph S K.space T.model := DefinableHomeomorph.of_invFunOn
    R.map_bijective R.map_definable (S.definableMap_invFunOn R.map_definable R.map_bijective)
    R.map_continuous (continuousOn_invFunOn_of_compact_bijOn R.isCompact_space R.map_continuous R.map_bijective)
  let E := (DefinableHomeomorph.refl
    (show DefinableSetOf S.Definable C from hC)).prod Rhomeo
  let T' : DefinableFamilyTrivialization S X Y C := {
    model := K.space
    definable_model := R.space_definable
    modelParts := G
    definable_modelParts := hG
    modelParts_subset := hSub
    homeomorph := E.trans T.homeomorph
    preserves_base := fun q hq => T.preserves_base _ (E.maps_forward hq)
    compatible := fun i q hq => (T.compatible i _ (E.maps_forward hq)).trans (hI i q.2 hq.2) }
  exact ⟨I, T', rfl, fun _ => rfl, fun _ _ => rfl⟩

variable [Finite ι]

/-- A compatible trivialization with a compact model also has a compatible
polyhedral model. The same triangulation of the model serves over the whole base. -/
theorem exists_triangulatedModel (T : DefinableFamilyTrivialization S X Y C)
    (hC : S.Definable C) (hModel : IsCompact T.model) :
    ∃ (K : SimplicialComplex ℝ (Rn n)) (I : ι → Finset (SimplexFace K)), K.faces.Finite ∧
      ∃ T' : DefinableFamilyTrivialization S X Y C,
        T'.model = K.space ∧ ∀ i, T'.modelParts i = ⋃ s ∈ I i, s.interior := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let eι := Fintype.equivFin ι
  let parts := List.ofFn (fun j => T.modelParts (eι.symm j))
  have hParts : ∀ B ∈ parts, S.Definable B ∧ B ⊆ T.model := by
    intro B hB
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB
    exact ⟨T.definable_modelParts (eι.symm j), T.modelParts_subset (eι.symm j)⟩
  obtain ⟨R⟩ := S.hasDefinableTriangulation n T.definable_model hModel parts hParts
  have hPartMem (i : ι) : T.modelParts i ∈ parts :=
    List.mem_ofFn.mpr ⟨eι i, by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨I, T', hSpace, hModelParts, _⟩ := T.exists_trivialization_of_triangulated_model hC R hPartMem
  exact ⟨R.complex, I, R.finite_faces, T', hSpace, hModelParts⟩

/-- A real compatible trivialization over a large base yields a compatible
triangulation of a closed bounded generic fiber. -/
theorem hasCompatibleGenericTriangulation [DefinableRealField S] (T : DefinableFamilyTrivialization S X Y C)
    (p : DefinableType S m) (hC : p.large C) (hX : DefinableSetOf S.Definable X)
    (hClosed : IsClosed (p.fiber X)) (hBound : HasCoordinateBound (p.fiber X)) :
    p.HasCompatibleGenericTriangulation X Y := by
  letI : p.toFilter.NeBot := p.toFilter_neBot
  have hK := (genericFiber_closed_bounded_iff_eventually_isCompact hX).mp ⟨hClosed, hBound⟩
  have hNear : ∀ᶠ t in p.toFilter, t ∈ C :=
    (p.mem_toFilter_iff_of_definable (p.large_definable hC)).mpr hC
  obtain ⟨t, ht, hCompact⟩ := (hNear.and hK).exists
  have hModel := T.isCompact_model_of_isCompact_fiber ht hCompact
  obtain ⟨K, I, hFinite, T', hSpace, hParts⟩ := T.exists_triangulatedModel (p.large_definable hC) hModel
  obtain ⟨Γ, hΓ, H, hGraph, hCompatible⟩ := T'.exists_genericHomeomorph p hC
  let E : p.extend K.space ≃ₜ p.extend T'.model :=
    Homeomorph.setCongr (congrArg (fun A => p.extend A) hSpace.symm)
  refine ⟨K, I, hFinite, Γ, hΓ, E.trans H, ?_, ?_⟩
  · intro u v
    rw [hGraph]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨(E.symm ⟨u, hu⟩).property, ?_⟩
      exact he
    · rintro ⟨hu, he⟩
      exact ⟨(E ⟨u, hu⟩).property, he⟩
  · intro i x
    rw [← p.extend_openFaces (I i), ← hParts i]
    exact hCompatible i (E x)

end DefinableFamilyTrivialization

end LeanOMIN
