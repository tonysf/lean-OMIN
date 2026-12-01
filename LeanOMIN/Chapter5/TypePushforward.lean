import LeanOMIN.Chapter5.TypeDimension
import LeanOMIN.Chapter5.TypeSpace
import LeanOMIN.Ominimal.MapOperations

/-!
# Definable maps on type spaces

A map definable on a large set transports the type by definable preimage.
For a total definable map this construction is continuous in the Stone topologies.
-/

open Set Filter

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {m n k : ℕ} {D : Set (Rn m)}
  {f : Rn m → Rn n} {B : Set (Rn n)}

private theorem decide_definable_map_filter (p : DefinableType S m) (hD : p.large D)
    (hf : S.DefinableMap D f) (hB : S.Definable B) :
    B ∈ p.toFilter.map f ∨ Bᶜ ∈ p.toFilter.map f := by
  let P := {x ∈ D | f x ∈ B}
  have hP : S.Definable P := S.definable_preimageOn hf hB
  rcases p.large_or_large_compl hP with hIn | hOut
  · left
    rw [Filter.mem_map]
    exact mem_of_superset ((p.mem_toFilter_iff_of_definable hP).mpr hIn)
      (fun x (hx : x ∈ P) => hx.2)
  · right
    rw [Filter.mem_map]
    have hInter := p.large_inter hD hOut
    apply (p.mem_toFilter_iff).mpr
    exact ⟨D ∩ Pᶜ, hInter, fun x hx hBx => hx.2 (show x ∈ P from ⟨hx.1, hBx⟩)⟩

/-- The pushforward of a type by a map definable on a large domain. -/
noncomputable def mapOn (p : DefinableType S m) (hD : p.large D)
    (hf : S.DefinableMap D f) : DefinableType S n :=
  ofFilter S (p.toFilter.map f) (p.toFilter_neBot.map _)
    (fun _ hB => decide_definable_map_filter p hD hf hB)

theorem mapOn_large_iff (p : DefinableType S m) (hD : p.large D) (hf : S.DefinableMap D f)
    (hB : S.Definable B) : (p.mapOn hD hf).large B ↔ p.large {x ∈ D | f x ∈ B} := by
  have hPreimage : S.Definable (D ∩ f ⁻¹' B) := S.definable_preimageOn hf hB
  change (p.mapOn hD hf).large B ↔ p.large (D ∩ f ⁻¹' B)
  rw [mapOn, large_ofFilter_iff_of_definable _ _ _ hB, Filter.mem_map,
    ← p.mem_toFilter_iff_of_definable hPreimage]
  rw [inter_mem_iff, and_iff_right ((p.mem_toFilter_iff).mpr ⟨D, hD, Subset.rfl⟩)]

/-- Pushforward by a total definable map. -/
noncomputable def map (p : DefinableType S m) (hf : S.DefinableMap univ f) : DefinableType S n :=
  p.mapOn p.large_univ hf

theorem map_large_iff (p : DefinableType S m) (hf : S.DefinableMap univ f)
    (hB : S.Definable B) : (p.map hf).large B ↔ p.large (f ⁻¹' B) := by
  simpa only [map, mem_univ, true_and, setOf_mem_eq] using p.mapOn_large_iff p.large_univ hf hB

@[simp] theorem map_principal (hf : S.DefinableMap univ f) (x : Rn m) :
    (principal S x).map hf = principal S (f x) := by
  apply ext_large
  intro B
  by_cases hB : S.Definable B
  · have hPreimage : S.Definable (f ⁻¹' B) := by
      simpa only [mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn hf hB
    rw [map_large_iff _ hf hB, principal_large_iff _ hPreimage, principal_large_iff _ hB]
    rfl
  · exact ⟨fun h => (hB (((principal S x).map hf).large_definable h)).elim,
      fun h => (hB ((principal S (f x)).large_definable h)).elim⟩

/-- Pushforwards agree with composition of total definable maps. -/
theorem map_comp (p : DefinableType S m) (hf : S.DefinableMap univ f)
    {g : Rn n → Rn k} (hg : S.DefinableMap univ g) :
    (p.map hf).map hg = p.map (S.definable_comp hf hg (mapsTo_univ _ _)) := by
  let hgf := S.definable_comp hf hg (mapsTo_univ _ _)
  apply ext_large
  intro B
  by_cases hB : S.Definable B
  · have hPreimage : S.Definable (g ⁻¹' B) := by
      simpa only [mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn hg hB
    exact (map_large_iff _ hg hB).trans ((map_large_iff _ hf hPreimage).trans
      (map_large_iff _ hgf hB).symm)
  · exact ⟨fun h => (hB (((p.map hf).map hg).large_definable h)).elim,
      fun h => (hB ((p.map hgf).large_definable h)).elim⟩

/-- A total definable map acts continuously on Stone spaces. -/
theorem continuous_map (hf : S.DefinableMap univ f) :
    Continuous (fun p : DefinableType S m => p.map hf) := by
  apply (isTopologicalBasis_basicClopen S n).continuous_iff.mpr
  rintro U ⟨B, rfl⟩
  have hPreimage : S.Definable (f ⁻¹' B.val) := by
    simpa only [mem_univ, true_and, setOf_mem_eq] using S.definable_preimageOn hf B.property
  have he : (fun p : DefinableType S m => p.map hf) ⁻¹' basicClopen B =
      basicClopen (⟨f ⁻¹' B.val, hPreimage⟩ : DefinableSet S m) := by
    ext p
    exact (mem_basicClopen_iff (p.map hf) B).trans ((p.map_large_iff hf B.property).trans
      (mem_basicClopen_iff p (⟨f ⁻¹' B.val, hPreimage⟩ : DefinableSet S m)).symm)
  rw [he]
  exact (isClopen_basicClopen _).isOpen

/-- Definable pushforward does not increase type dimension. -/
theorem dim_mapOn_le (p : DefinableType S m) (hD : p.large D)
    (hf : S.DefinableMap D f) : (p.mapOn hD hf).dim ≤ p.dim := by
  obtain ⟨A, hSub, hA, hDim⟩ := p.exists_large_subset_dim_eq hD
  have hfA := S.definable_restrict hSub (p.large_definable hA) hf
  have hImage : (p.mapOn hD hf).large (f '' A) := by
    have hDef := S.definable_image hfA
    apply (p.mapOn_large_iff hD hf hDef).mpr
    exact p.large_mono hA (fun x hx => ⟨hSub hx, mem_image_of_mem f hx⟩)
      (S.definable_preimageOn hf hDef)
  exact WithBot.coe_le_coe.mp
    (((p.mapOn hD hf).dim_le_of_large hImage).trans ((S.dim_image_le hfA).trans_eq hDim))

/-- A definable map injective on its large domain preserves the dimension of the type. -/
theorem dim_mapOn_eq (p : DefinableType S m) (hD : p.large D)
    (hf : S.DefinableMap D f) (hInj : InjOn f D) : (p.mapOn hD hf).dim = p.dim := by
  apply le_antisymm (p.dim_mapOn_le hD hf)
  obtain ⟨B, hB, hDim⟩ := (p.mapOn hD hf).exists_large_dim_eq
  have hBDef := (p.mapOn hD hf).large_definable hB
  let A := {x ∈ D | f x ∈ B}
  have hA : p.large A := (p.mapOn_large_iff hD hf hBDef).mp hB
  have hSub : A ⊆ D := fun _ hx => hx.1
  have hfA := S.definable_restrict hSub (p.large_definable hA) hf
  have hImage : f '' A ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hDimA := S.dim_image_eq hfA (hInj.mono hSub)
  exact WithBot.coe_le_coe.mp
    ((p.dim_le_of_large hA).trans (hDimA.symm.le.trans ((S.dim_mono hImage).trans_eq hDim)))

end LeanOMIN.DefinableType
