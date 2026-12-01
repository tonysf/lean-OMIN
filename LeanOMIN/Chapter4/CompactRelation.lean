import LeanOMIN.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact

open Set Function

namespace LeanOMIN

/-- A compact relation with a bijective first projection is the graph of a
continuous map on the image of that projection. -/
theorem exists_continuousOn_of_compact_bijective_fst {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [Inhabited Y]
    {R : Set (X × Y)} {A : Set X} (hR : IsCompact R) (hProj : BijOn Prod.fst R A) :
    ∃ f : X → Y, ContinuousOn f A ∧ rawGraph A f = R := by
  classical
  let π := hProj.mapsTo.restrict Prod.fst R A
  have hπ : Continuous π := continuous_fst.continuousOn.mapsToRestrict hProj.mapsTo
  letI : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let e : R ≃ₜ A := IsHomeomorph.homeomorph π
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hπ, hProj.bijective⟩)
  let f (x : X) := if hx : x ∈ A then (e.symm ⟨x, hx⟩).val.2 else default
  have hMem (x : X) (hx : x ∈ A) : (x, f x) ∈ R := by
    let r := e.symm ⟨x, hx⟩
    have h₁ : r.val.1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have h₂ : r.val.2 = f x := by simp only [r, f, dif_pos hx]
    have he : r.val = (x, f x) := Prod.ext h₁ h₂
    exact he ▸ r.property
  refine ⟨f, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    convert (continuous_snd.comp continuous_subtype_val).comp e.symm.continuous using 1
    funext x
    simp only [Set.restrict, f, dif_pos x.property, Function.comp_apply]
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy⟩
      change y = f x at hy
      rw [hy]
      exact hMem x hx
    · intro hy
      have hx : x ∈ A := hProj.mapsTo hy
      exact ⟨hx, congrArg Prod.snd (hProj.injOn hy (hMem x hx) rfl)⟩

/-- If both projections of a graph are bijective, its map is a bijection. -/
theorem bijOn_of_bijective_snd_rawGraph {X Y : Type*} {A : Set X} {B : Set Y} {f : X → Y}
    (h : BijOn Prod.snd (rawGraph A f) B) : BijOn f A B := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact h.mapsTo (show (x, f x) ∈ rawGraph A f from ⟨hx, rfl⟩)
  · intro x hx y hy he
    exact congrArg Prod.fst (h.injOn (show (x, f x) ∈ rawGraph A f from ⟨hx, rfl⟩)
      (show (y, f y) ∈ rawGraph A f from ⟨hy, rfl⟩) he)
  · intro y hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, he⟩ := h.surjOn hy
    exact ⟨x, hx, ht.symm.trans he⟩

/-- The inverse of a continuous bijection from a compact set to a Hausdorff
space is continuous on its domain. -/
theorem continuousOn_invFunOn_of_compact_bijOn {X Y : Type*} [TopologicalSpace X]
    [Nonempty X] [TopologicalSpace Y] [T2Space Y] {A : Set X} {B : Set Y} {f : X → Y}
    (hA : IsCompact A) (hf : ContinuousOn f A) (hBij : BijOn f A B) :
    ContinuousOn (invFunOn f A) B := by
  let g := hBij.mapsTo.restrict f A B
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let e : A ≃ₜ B := IsHomeomorph.homeomorph g
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hf.mapsToRestrict hBij.mapsTo, hBij.bijective⟩)
  apply continuousOn_iff_continuous_restrict.mpr
  have hEq : B.restrict (invFunOn f A) = fun y : B => (e.symm y).val := by
    funext y
    obtain ⟨x, hx, hxy⟩ := hBij.surjOn y.property
    have he : e ⟨x, hx⟩ = y := Subtype.ext hxy
    have hy : (e.symm y).val = x := congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)
    change invFunOn f A y.val = (e.symm y).val
    rw [hy, ← hxy]
    exact hBij.injOn.leftInvOn_invFunOn hx
  rw [hEq]
  exact continuous_subtype_val.comp e.symm.continuous

end LeanOMIN
