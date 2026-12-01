import LeanOMIN.Chapter5.HardtReduction

/-!
# Trivializations of definable families of scalar functions

Coste 5.24 uses a compatible trivialization of the domains and a
parameter-preserving homeomorphism of the full target line.
-/

open Set Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

abbrev FullLineFamily (m : ℕ) : Set (Rn m × Rn 1) := univ

namespace DefinableFamilyMap

variable {S : OMinStructure} {m n k : ℕ}
variable {X : Set (Rn m × Rn n)} {Z : Set (Rn m × Rn k)}

/-- Restrict both sides of a family map to a common definable base. -/
def restrictBase (f : DefinableFamilyMap S X Z) {B : Set (Rn m)} (hB : S.Definable B) :
    DefinableFamilyMap S (restrictFamily X B) (restrictFamily Z B) where
  toFun := f.toFun
  definable_domain := definable_restrictFamily f.definable_domain hB
  definable_toFun := S.definable_restrict (fun _ hx => hx.2)
    (definable_restrictFamily f.definable_domain hB) f.definable_toFun
  mapsInto := fun q hq => ⟨hq.1, f.mapsInto q hq.2⟩

theorem fiber_graph_restrictBase_eq (f : DefinableFamilyMap S X Z)
    (p : DefinableType S m) {B : Set (Rn m)} (hB : p.large B) :
    p.fiber (f.restrictBase (p.large_definable hB)).graph = p.fiber f.graph := by
  have hGraph : (f.restrictBase (p.large_definable hB)).graph = restrictFamily f.graph B := by
    ext ⟨t, w⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (splitAtEquiv n k).symm.surjective w
    rw [splitAtEquiv_symm_apply, mem_graph_append_iff]
    change (t ∈ B ∧ (t, u) ∈ X) ∧ v = f.toFun (t, u) ↔
      t ∈ B ∧ (t, Fin.append u v) ∈ f.graph
    rw [mem_graph_append_iff, and_assoc]
  rw [hGraph, p.fiber_restrictFamily_eq hB]

theorem genericMap_restrictBase_val [DefinableRealField S] (f : DefinableFamilyMap S X Z)
    (p : DefinableType S m) {B : Set (Rn m)} (hB : p.large B) (u : p.fiber (restrictFamily X B)) :
    ((f.restrictBase (p.large_definable hB)).genericMap p.toFilter u).val =
      (f.genericMap p.toFilter ((Homeomorph.setCongr (p.fiber_restrictFamily_eq hB X)) u)).val := by
  apply ((f.restrictBase (p.large_definable hB)).genericMap_eq_iff_mem_graph u _).mpr
  change Fin.append u.val _ ∈ p.fiber (f.restrictBase (p.large_definable hB)).graph
  rw [f.fiber_graph_restrictBase_eq p hB]
  exact f.genericMap_mem_graph ((Homeomorph.setCongr (p.fiber_restrictFamily_eq hB X)) u)

/-- A fixed definable scalar map regarded as a constant family of maps. -/
def constantToLine (m : ℕ) {F : Set (Rn n)} {g : Rn n → Rn 1}
    (hF : S.Definable F) (hg : S.DefinableMap F g) :
    DefinableFamilyMap S ((univ : Set (Rn m)) ×ˢ F) (FullLineFamily m) where
  toFun q := g q.2
  definable_domain := S.definable_prod S.definable_univ hF
  definable_toFun := S.definable_comp
    (S.definable_restrict (subset_univ _) (S.definable_prod S.definable_univ hF)
      (S.definableMap_prod_snd (Rn m) (Rn n))) hg (fun _ h => h.2)
  mapsInto := fun _ _ => mem_univ _

end DefinableFamilyMap

/-- A compatible trivialization of scalar functions. Both homeomorphisms
preserve the base, and the same model function is used on every fiber. -/
structure DefinableFunctionTrivialization (S : OMinStructure) {m n : ℕ} {ι : Type*}
    {X : Set (Rn m × Rn n)} (f : DefinableFamilyMap S X (FullLineFamily m))
    (Y : ι → Set (Rn m × Rn n)) (C : Set (Rn m)) where
  domain : DefinableFamilyTrivialization S X Y C
  modelFunction : Rn n → Rn 1
  definable_modelFunction : S.DefinableMap domain.model modelFunction
  rangeHomeomorph : DefinableHomeomorph S (restrictFamily (FullLineFamily m) C)
    (restrictFamily (FullLineFamily m) C)
  range_preserves_base : ∀ q ∈ restrictFamily (FullLineFamily m) C,
    (rangeHomeomorph.forward q).1 = q.1
  commutes : ∀ q ∈ C ×ˢ domain.model,
    f.toFun (domain.homeomorph.forward q) = (rangeHomeomorph.forward (q.1, modelFunction q.2)).2

namespace DefinableFunctionTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
variable {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
variable {C D : Set (Rn m)}

/-- Restrict a function trivialization and both its homeomorphisms
to a smaller definable base. -/
def restrict (T : DefinableFunctionTrivialization S f Y C)
    (hD : S.Definable D) (hDC : D ⊆ C) : DefinableFunctionTrivialization S f Y D where
  domain := T.domain.restrict f.definable_domain hD hDC
  modelFunction := T.modelFunction
  definable_modelFunction := T.definable_modelFunction
  rangeHomeomorph := T.rangeHomeomorph.restrict
    (fun _ h => ⟨hDC h.1, h.2⟩) (fun _ h => ⟨hDC h.1, h.2⟩)
    (definable_restrictFamily S.definable_univ hD) (definable_restrictFamily S.definable_univ hD)
    fun q hq => by
      change (T.rangeHomeomorph.forward q).1 ∈ D ∧ T.rangeHomeomorph.forward q ∈ FullLineFamily m ↔
        q.1 ∈ D ∧ q ∈ FullLineFamily m
      rw [T.range_preserves_base q hq]
      simp
  range_preserves_base := fun q hq => T.range_preserves_base q ⟨hDC hq.1, hq.2⟩
  commutes := fun q hq => T.commutes q ⟨hDC hq.1, hq.2⟩

end DefinableFunctionTrivialization

/-- Use compactness of the type space to turn type-local trivializations
of a family of functions into a finite definable partition. -/
theorem OMinStructure.exists_functionTrivialization_partition_of_type_local (S : OMinStructure)
    {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
    {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hLocal : ∀ p : DefinableType S m, ∃ C, p.large C ∧
      Nonempty (DefinableFunctionTrivialization S f Y C)) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) :=
  S.exists_partition_of_type_local hLocal fun ⟨T⟩ hD hDC => ⟨T.restrict hD hDC⟩

end LeanOMIN
