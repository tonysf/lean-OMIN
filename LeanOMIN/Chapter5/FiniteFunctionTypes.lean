import LeanOMIN.Chapter5.FiniteFiberTypes
import LeanOMIN.Chapter5.FunctionFamilyDescent

open Set

namespace LeanOMIN

namespace DefinableFunctionTrivialization

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

private def rangeTrivialization (T : DefinableFunctionTrivialization S f Y C) :
    DefinableFamilyTrivialization S (FullLineFamily m) (fun _ : Empty => (∅ : Set (Rn m × Rn 1))) C where
  model := univ
  definable_model := S.definable_univ
  modelParts := fun _ => ∅
  definable_modelParts := fun _ => S.definable_empty
  modelParts_subset := fun _ => empty_subset _
  homeomorph := T.rangeHomeomorph
  preserves_base := T.range_preserves_base
  compatible := fun i => i.elim

/-- Restrict the target homeomorphism of a function trivialization to a
single parameter. -/
def rangeFiberHomeomorph (T : DefinableFunctionTrivialization S f Y C) {t : Rn m} (ht : t ∈ C) :
    DefinableHomeomorph S (univ : Set (Rn 1)) (univ : Set (Rn 1)) :=
  T.rangeTrivialization.fiberHomeomorph ht

@[simp] theorem rangeFiberHomeomorph_forward (T : DefinableFunctionTrivialization S f Y C)
    {t : Rn m} (ht : t ∈ C) (y : Rn 1) :
    (T.rangeFiberHomeomorph ht).forward y = (T.rangeHomeomorph.forward (t, y)).2 := rfl

/-- Source and target homeomorphisms conjugate any two functions on fibers
of a common function trivialization. -/
theorem exists_fiberConjugacy (T : DefinableFunctionTrivialization S f Y C) {r t : Rn m}
    (hr : r ∈ C) (ht : t ∈ C) :
    ∃ (e : DefinableHomeomorph S (familyFiber X r) (familyFiber X t))
      (L : DefinableHomeomorph S (univ : Set (Rn 1)) univ),
      ∀ x ∈ familyFiber X r, f.toFun (t, e.forward x) = L.forward (f.toFun (r, x)) := by
  let e (p : Rn m) (hp : p ∈ C) := T.domain.fiberHomeomorph hp
  let L (p : Rn m) (hp : p ∈ C) := T.rangeFiberHomeomorph hp
  have hDiagram {p : Rn m} (hp : p ∈ C) {z : Rn n} (hz : z ∈ T.domain.model) :
      f.toFun (p, (e p hp).forward z) = (L p hp).forward (T.modelFunction z) := by
    have hPair : T.domain.homeomorph.forward (p, z) = (p, (e p hp).forward z) :=
      Prod.ext (T.domain.preserves_base (p, z) ⟨hp, hz⟩) rfl
    have h := T.commutes (p, z) ⟨hp, hz⟩
    rw [hPair] at h
    exact h
  refine ⟨(e r hr).symm.trans (e t ht), (L r hr).symm.trans (L t ht), fun x hx => ?_⟩
  let z := (e r hr).inverse x
  have hz : z ∈ T.domain.model := (e r hr).maps_inverse hx
  have hzg : (e r hr).forward z = x := (e r hr).invOn.2 hx
  have hrDiagram := hDiagram hr hz
  rw [hzg] at hrDiagram
  change f.toFun (t, (e t ht).forward z) = (L t ht).forward ((L r hr).inverse (f.toFun (r, x)))
  rw [hDiagram ht hz, hrDiagram, (L r hr).invOn.1 (mem_univ (T.modelFunction z))]

end DefinableFunctionTrivialization

/-- A finite collection of real parameter fibers represents all definable
function types, allowing homeomorphisms of the source and of the target line. -/
def HasFiniteFunctionTypes {S : OMinStructure} {m n : ℕ} {X : Set (Rn m × Rn n)}
    (f : DefinableFamilyMap S X (FullLineFamily m)) : Prop :=
  ∃ R : Set (Rn m), R.Finite ∧ ∀ t : Rn m, ∃ r ∈ R,
    ∃ (e : DefinableHomeomorph S (familyFiber X r) (familyFiber X t))
      (L : DefinableHomeomorph S (univ : Set (Rn 1)) univ),
      ∀ x ∈ familyFiber X r, f.toFun (t, e.forward x) = L.forward (f.toFun (r, x))

/-- Coste, Corollary 5.27, from a finite function trivialization partition. -/
theorem IsDefinablePartition.hasFiniteFunctionTypes {S : OMinStructure} {m n : ℕ} {ι : Type*}
    {X : Set (Rn m × Rn n)} {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    {P : Set (Set (Rn m))} (hP : IsDefinablePartition S univ P)
    (hTriv : ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C)) : HasFiniteFunctionTypes f := by
  classical
  letI : Finite P := hP.finite.to_subtype
  choose r hr using fun i : P => hP.nonempty i.val i.property
  refine ⟨range r, finite_range r, fun t => ?_⟩
  have ht : t ∈ ⋃₀ P := hP.cover.symm ▸ mem_univ t
  obtain ⟨C, hC, htC⟩ := ht
  obtain ⟨T⟩ := hTriv C hC
  let b : P := ⟨C, hC⟩
  exact ⟨r b, mem_range_self b, T.exists_fiberConjugacy (hr b) htC⟩

/-- Coste, Corollary 5.27, given the generic models used in the proof of 5.24. -/
theorem OMinStructure.hasFiniteFunctionTypes_of_generic_models (S : OMinStructure)
    {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)}
    {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hModels : ∀ p : DefinableType S m, p.HasGenericFunctionModel f Y) : HasFiniteFunctionTypes f := by
  obtain ⟨_, hP, hTriv⟩ := S.exists_functionTrivialization_partition_of_generic_models hY hModels
  exact hP.hasFiniteFunctionTypes hTriv

end LeanOMIN
