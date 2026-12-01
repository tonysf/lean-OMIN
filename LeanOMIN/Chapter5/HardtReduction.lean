import LeanOMIN.Chapter5.DefinableHomeomorph
import LeanOMIN.Chapter5.FamilyHomeomorphism
import LeanOMIN.Chapter5.PolyhedronExtension
import LeanOMIN.Chapter5.TypeCompactCover

/-!
# The type-space reduction of Hardt triviality

Coste, Theorem 5.22. A compatible generic homeomorphism with a constant
model descends to a real trivialization on a large set. If one exists at
every type, compactness yields a finite definable partition.
-/

open Set Filter Function Geometry
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

/-- A parameter-preserving definable homeomorphism with a constant model,
compatible with the selected subfamilies. -/
structure DefinableFamilyTrivialization (S : OMinStructure) {m n : ℕ} {ι : Type*}
    (X : Set (Rn m × Rn n)) (Y : ι → Set (Rn m × Rn n)) (C : Set (Rn m)) where
  model : Set (Rn n)
  definable_model : S.Definable model
  modelParts : ι → Set (Rn n)
  definable_modelParts : ∀ i, S.Definable (modelParts i)
  modelParts_subset : ∀ i, modelParts i ⊆ model
  homeomorph : DefinableHomeomorph S (C ×ˢ model) (restrictFamily X C)
  preserves_base : ∀ q ∈ C ×ˢ model, (homeomorph.forward q).1 = q.1
  compatible : ∀ i q, q ∈ C ×ˢ model → (homeomorph.forward q ∈ Y i ↔ q.2 ∈ modelParts i)

namespace DefinableFamilyTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {Y : ι → Set (Rn m × Rn n)} {C D : Set (Rn m)}

/-- Restrict a compatible trivialization to a definable subset of the base. -/
def restrict (T : DefinableFamilyTrivialization S X Y C) (hX : DefinableSetOf S.Definable X)
    (hD : S.Definable D) (hDC : D ⊆ C) : DefinableFamilyTrivialization S X Y D where
  model := T.model
  definable_model := T.definable_model
  modelParts := T.modelParts
  definable_modelParts := T.definable_modelParts
  modelParts_subset := T.modelParts_subset
  homeomorph := T.homeomorph.restrict (fun _ h => ⟨hDC h.1, h.2⟩)
    (fun _ h => ⟨hDC h.1, h.2⟩) (S.definable_prod hD T.definable_model)
    (definable_restrictFamily hX hD) fun q hq => by
      change (T.homeomorph.forward q).1 ∈ D ∧ T.homeomorph.forward q ∈ X ↔
        q.1 ∈ D ∧ q.2 ∈ T.model
      rw [T.preserves_base q hq]
      simp only [(T.homeomorph.maps_forward hq).2, hq.2, and_true]
  preserves_base := fun q hq => T.preserves_base q ⟨hDC hq.1, hq.2⟩
  compatible := fun i q hq => T.compatible i q ⟨hDC hq.1, hq.2⟩

end DefinableFamilyTrivialization

/-- The compactness step of Hardt's theorem. Type-local compatible trivializations
provide a finite definable partition by base sets with compatible trivializations. -/
theorem OMinStructure.exists_trivialization_partition_of_type_local (S : OMinStructure)
    {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X)
    (hLocal : ∀ p : DefinableType S m, ∃ C, p.large C ∧
      Nonempty (DefinableFamilyTrivialization S X Y C)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) :=
  S.exists_partition_of_type_local hLocal fun ⟨T⟩ hD hDC => ⟨T.restrict hX hD hDC⟩

namespace DefinableFamilyMap

open DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)}
    {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}

/-- The preimage of a subfamily under a parameter-preserving family map. -/
def preimageFamily (f : DefinableFamilyMap S X Y) (A : Set (Rn m × Rn k)) : Set (Rn m × Rn n) :=
  {q ∈ X | (q.1, f.toFun q) ∈ A}

theorem definable_preimageFamily (f : DefinableFamilyMap S X Y) {A : Set (Rn m × Rn k)}
    (hA : DefinableSetOf S.Definable A) : DefinableSetOf S.Definable (f.preimageFamily A) :=
  S.definable_preimageOn (S.definableMap_prodMk
    (S.definable_restrict (subset_univ _) f.definable_domain (S.definableMap_prod_fst _ _)) f.definable_toFun) hA

/-- Generic fibers commute with preimages of subfamilies. -/
theorem mem_genericFiber_preimageFamily_iff (f : DefinableFamilyMap S X Y) (A : Set (Rn m × Rn k))
    (u : Fin n → DefinableGerm S l) :
    u ∈ genericFiber S l (f.preimageFamily A) ↔
      ∃ hu : u ∈ genericFiber S l X, (f.genericMap l ⟨u, hu⟩).val ∈ genericFiber S l A := by
  obtain ⟨U, hU, rfl⟩ := exists_vectorRep u
  rw [vectorOfFun_mem_genericFiber_iff]
  constructor
  · intro h
    let x : genericFiber S l X := ⟨vectorOfFun U hU,
      (vectorOfFun_mem_genericFiber_iff hU).mpr (h.mono fun _ ht => ht.1)⟩
    refine ⟨x.property, ?_⟩
    obtain ⟨V, hV, hEq⟩ := exists_vectorRep (f.genericMap l x).val
    have hRep := f.genericMap_reps_eventually x (hu := hU) rfl hEq
    rw [← hEq, vectorOfFun_mem_genericFiber_iff]
    filter_upwards [h, hRep] with t ht he
    rw [he.2]
    exact ht.2
  · rintro ⟨hX, hA⟩
    let x : genericFiber S l X := ⟨vectorOfFun U hU, hX⟩
    obtain ⟨V, hV, hEq⟩ := exists_vectorRep (f.genericMap l x).val
    have hRep := f.genericMap_reps_eventually x (hu := hU) rfl hEq
    change (f.genericMap l x).val ∈ genericFiber S l A at hA
    rw [← hEq, vectorOfFun_mem_genericFiber_iff] at hA
    filter_upwards [hA, hRep] with t ht he
    exact ⟨he.1, he.2 ▸ ht⟩

end DefinableFamilyMap

namespace DefinableType

open DefinableGerm DefinableFamilyMap

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {Y : ι → Set (Rn m × Rn n)}

/-- A generic homeomorphism with a constant model descends to a compatible
trivialization over a large real set of parameters. -/
theorem exists_trivialization_of_constant_genericModel [DefinableRealField S] [Finite ι]
    (p : DefinableType S m) (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (F : Set (Rn n)) (hF : S.Definable F) (G : ι → Set (Rn n))
    (hG : ∀ i, S.Definable (G i)) (hGF : ∀ i, G i ⊆ F)
    {Γ : Set (Rn m × Rn (n + n))} (hΓ : DefinableSetOf S.Definable Γ)
    (H : p.extend F ≃ₜ p.fiber X) (hGraph : p.IsGenericGraph Γ H)
    (hComp : ∀ i (x : p.extend F), (H x).val ∈ p.fiber (Y i) ↔ x.val ∈ p.extend (G i)) :
    ∃ C, p.large C ∧ Nonempty (DefinableFamilyTrivialization S X Y C) := by
  let M := (univ : Set (Rn m)) ×ˢ F
  let MPart (i : ι) := (univ : Set (Rn m)) ×ˢ G i
  have hM : DefinableSetOf S.Definable M := S.definable_prod S.definable_univ hF
  have hPart (i : ι) : DefinableSetOf S.Definable (MPart i) := S.definable_prod S.definable_univ (hG i)
  obtain ⟨A, hA, f, g, hf, _, e, he, heInv⟩ := p.exists_familyHomeomorph_of_genericGraph hΓ hM hX H hGraph
  let AModel := restrictFamily M A
  let ATarget := restrictFamily X A
  let eM := Homeomorph.setCongr (p.fiber_restrictFamily_eq hA M)
  have hEqPart (i : ι) : p.fiber (f.preimageFamily (Y i)) = p.fiber (restrictFamily (MPart i) A) := by
    ext x
    rw [p.fiber_restrictFamily_eq hA (MPart i)]
    change x ∈ genericFiber S p.toFilter (f.preimageFamily (Y i)) ↔ x ∈ p.extend (G i)
    rw [f.mem_genericFiber_preimageFamily_iff]
    constructor
    · rintro ⟨hx, hOut⟩
      let u : p.fiber AModel := ⟨x, hx⟩
      have hVal := hGraph.genericMap_eq hA f hf u
      exact (hComp i (eM u)).mp (hVal ▸ hOut)
    · intro hx
      have hSub : p.extend (G i) ⊆ p.fiber M :=
        genericFiber_mono (fun _ h => ⟨h.1, hGF i h.2⟩)
      have hu : x ∈ p.fiber AModel := (p.fiber_restrictFamily_eq hA M).symm ▸ hSub hx
      let u : p.fiber AModel := ⟨x, hu⟩
      have hVal := hGraph.genericMap_eq hA f hf u
      exact ⟨hu, hVal.symm ▸ (hComp i (eM u)).mpr hx⟩
  have hNear (i : ι) : ∀ᶠ t in p.toFilter, ∀ u,
      (t, u) ∈ f.preimageFamily (Y i) ↔ (t, u) ∈ restrictFamily (MPart i) A :=
    (genericFiber_eq_iff_eventually (f.definable_preimageFamily (hY i))
      (definable_restrictFamily (hPart i) (p.large_definable hA))).mp (hEqPart i)
  obtain ⟨E, hE, hEAll⟩ := p.mem_toFilter_iff.mp (eventually_all.mpr hNear)
  let C := A ∩ E
  have hC : p.large C := p.large_inter hA hE
  let forward (q : Rn m × Rn n) := (q.1, f.toFun q)
  let inverse (q : Rn m × Rn n) := (q.1, g.toFun q)
  have hForward : ContinuousOn forward AModel := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.continuous).congr he
  have hInverse : ContinuousOn inverse ATarget := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr heInv
  let eA : DefinableHomeomorph S AModel ATarget := {
    forward := forward
    inverse := inverse
    maps_forward := fun q hq => ⟨hq.1, f.mapsInto q hq |>.2⟩
    maps_inverse := fun q hq => ⟨hq.1, g.mapsInto q hq |>.2⟩
    invOn := ⟨fun q hq => by
      have h := congrArg Subtype.val (e.symm_apply_apply ⟨q, hq⟩)
      rw [heInv, he] at h
      exact h, fun q hq => by
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
      rw [he, heInv] at h
      exact h⟩
    definable_forward := S.definableMap_prodMk
      (S.definable_restrict (subset_univ _) f.definable_domain (S.definableMap_prod_fst _ _)) f.definable_toFun
    definable_inverse := S.definableMap_prodMk
      (S.definable_restrict (subset_univ _) g.definable_domain (S.definableMap_prod_fst _ _)) g.definable_toFun
    continuous_forward := hForward
    continuous_inverse := hInverse }
  let eC : DefinableHomeomorph S (C ×ˢ F) (restrictFamily X C) := eA.restrict
    (fun _ h => ⟨h.1.1, mem_univ _, h.2⟩) (fun _ h => ⟨h.1.1, h.2⟩)
    (S.definable_prod (p.large_definable hC) hF) (definable_restrictFamily hX (p.large_definable hC))
    (fun q hq => by
      change q.1 ∈ C ∧ forward q ∈ X ↔ q.1 ∈ C ∧ q.2 ∈ F
      have hIn : forward q ∈ X := (eA.maps_forward hq).2
      simp only [hIn, hq.2.2, and_true])
  refine ⟨C, hC, ⟨⟨F, hF, G, hG, hGF, eC, fun _ _ => rfl, ?_⟩⟩⟩
  intro i q hq
  have hqA : q ∈ AModel := ⟨hq.1.1, mem_univ _, hq.2⟩
  have hh := hEAll hq.1.2 i q.2
  change (q ∈ AModel ∧ forward q ∈ Y i) ↔ q.1 ∈ A ∧ q.1 ∈ univ ∧ q.2 ∈ G i at hh
  simpa only [eC, DefinableHomeomorph.restrict, eA, hqA, hq.1.1, mem_univ, true_and] using hh

/-- A triangulation of the generic fiber by the extension of a finite real
simplicial complex, with the selected subfamilies realized by open faces. -/
def HasCompatibleGenericTriangulation (p : DefinableType S m) (X : Set (Rn m × Rn n))
    (Y : ι → Set (Rn m × Rn n)) : Prop :=
  ∃ (K : SimplicialComplex ℝ (Rn n)) (I : ι → Finset (SimplexFace K)), K.faces.Finite ∧
    ∃ (Γ : Set (Rn m × Rn (n + n))), DefinableSetOf S.Definable Γ ∧
      ∃ (H : p.extend K.space ≃ₜ p.fiber X), p.IsGenericGraph Γ H ∧
        ∀ i (x : p.extend K.space), (H x).val ∈ p.fiber (Y i) ↔
          x.val ∈ ⋃ s ∈ I i, p.extendedFace true s

theorem exists_trivialization_of_generic_triangulation [DefinableRealField S] [Finite ι]
    (p : DefinableType S m) (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i)) (hTri : p.HasCompatibleGenericTriangulation X Y) :
    ∃ C, p.large C ∧ Nonempty (DefinableFamilyTrivialization S X Y C) := by
  obtain ⟨K, I, hFinite, Γ, hΓ, H, hGraph, hComp⟩ := hTri
  let G (i : ι) := ⋃ s ∈ I i, s.interior
  have hModel : S.Definable K.space := by
    have he : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set (Rn n)) := by ext x; simp [K.mem_space_iff]
    rw [he]
    exact S.definable_biUnion_finite hFinite fun s _ => S.definableConvexHull_finset s
  have hG (i : ι) : S.Definable (G i) :=
    S.definable_biUnion_finite (I i).finite_toSet fun s _ => s.definable_interior S
  have hSub (i : ι) : G i ⊆ K.space := by
    intro x hx
    obtain ⟨s, _, hxs⟩ := mem_iUnion₂.mp hx
    exact s.hull_subset_space (s.interior_subset_hull hxs)
  apply p.exists_trivialization_of_constant_genericModel hX hY K.space hModel G hG hSub hΓ H hGraph
  intro i x
  rw [show p.extend (G i) = _ from p.extend_openFaces (I i)]
  exact hComp i x

end DefinableType

/-- Hardt's finite partition follows once every type has a compatible generic triangulation. -/
theorem OMinStructure.exists_trivialization_partition_of_generic_triangulation (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)}
    {Y : ι → Set (Rn m × Rn n)} (hX : DefinableSetOf S.Definable X)
    (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hTri : ∀ p : DefinableType S m, p.HasCompatibleGenericTriangulation X Y) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFamilyTrivialization S X Y C) :=
  S.exists_trivialization_partition_of_type_local hX fun p =>
    p.exists_trivialization_of_generic_triangulation hX hY (hTri p)

end LeanOMIN
