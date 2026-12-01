import LeanOMIN.Chapter3.ConnectedComponents
import Mathlib.Topology.Connected.Clopen

open Set

namespace LeanOMIN

private theorem isClopen_connectedComponent_of_finiteRange {X : Type*} [TopologicalSpace X]
    (hFinite : (range (connectedComponent : X → Set X)).Finite) (x : X) :
    IsClopen (connectedComponent x) := by
  let others := range (connectedComponent : X → Set X) \ {connectedComponent x}
  have hOthers : others.Finite := hFinite.subset diff_subset
  have hEq : (connectedComponent x)ᶜ = ⋃₀ others := by
    ext y
    constructor
    · intro hy
      refine mem_sUnion.mpr ⟨connectedComponent y, ⟨mem_range_self y, ?_⟩, mem_connectedComponent⟩
      intro he
      have heq : connectedComponent y = connectedComponent x := mem_singleton_iff.mp he
      exact hy (heq ▸ mem_connectedComponent)
    · intro hy
      obtain ⟨_, ⟨⟨z, rfl⟩, hne⟩, hyz⟩ := mem_sUnion.mp hy
      intro hyx
      exact hne ((connectedComponent_eq hyz).trans (connectedComponent_eq hyx).symm)
  refine ⟨isClosed_connectedComponent, isClosed_compl_iff.mp ?_⟩
  rw [hEq, sUnion_eq_biUnion]
  apply hOthers.isClosed_biUnion
  intro U hU
  obtain ⟨z, rfl⟩ := hU.1
  exact isClosed_connectedComponent

private theorem preimage_connectedComponentIn {X : Type*} [TopologicalSpace X] {A : Set X}
    (x : A) :
    (Subtype.val : A → X) ⁻¹' connectedComponentIn A x.val = connectedComponent x := by
  rw [connectedComponentIn_eq_image x.property, preimage_image_eq _ Subtype.val_injective]

namespace OMinStructure

/-- Every connected component of a definable set is clopen in its relative topology. -/
theorem isClopen_connectedComponentIn (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (x : Rn n) :
    IsClopen ((Subtype.val : A → Rn n) ⁻¹' connectedComponentIn A x) := by
  by_cases hx : x ∈ A
  · have hFinite : (range (connectedComponent : A → Set A)).Finite := by
      refine ((S.finiteConnectedComponents hA).image (fun C => (Subtype.val : A → Rn n) ⁻¹' C)).subset ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨connectedComponentIn A y.val, ⟨y.val, y.property, rfl⟩, preimage_connectedComponentIn y⟩
    rw [← show (⟨x, hx⟩ : A).val = x from rfl, preimage_connectedComponentIn]
    exact isClopen_connectedComponent_of_finiteRange hFinite ⟨x, hx⟩
  · rw [connectedComponentIn_eq_empty hx, preimage_empty]
    exact isClopen_empty

/-- A set is definably preconnected if every definable relatively clopen
subset is empty or the whole set. -/
def DefinablyPreconnected (S : OMinStructure) {n : ℕ} (A : Set (Rn n)) : Prop :=
  ∀ B ⊆ A, S.Definable B →
    IsClopen ((Subtype.val : A → Rn n) ⁻¹' B) → B = ∅ ∨ B = A

/-- Coste's definable connectedness condition agrees with topological
preconnectedness on definable subsets of real space. -/
theorem isPreconnected_iff_definablyPreconnected (S : OMinStructure) [DefinableRealField S]
    {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    IsPreconnected A ↔ S.DefinablyPreconnected A := by
  constructor
  · intro h B hSub _ hClopen
    letI : PreconnectedSpace A := Subtype.preconnectedSpace h
    have hImage : Subtype.val '' ((Subtype.val : A → Rn n) ⁻¹' B) = B := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hSub]
    rcases isClopen_iff.mp hClopen with he | he
    · left
      rw [← hImage, he, image_empty]
    · right
      rw [← hImage, he, image_univ, Subtype.range_val]
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isPreconnected_empty
    have he := h (connectedComponentIn A x) (connectedComponentIn_subset A x)
      (S.definableConnectedComponentIn hA x) (S.isClopen_connectedComponentIn hA x)
    have heq : connectedComponentIn A x = A :=
      he.resolve_left (connectedComponentIn_nonempty_iff.mpr hx).ne_empty
    rw [← heq]
    exact isPreconnected_connectedComponentIn

theorem isConnected_iff_nonempty_and_definablyPreconnected (S : OMinStructure)
    [DefinableRealField S] {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    IsConnected A ↔ A.Nonempty ∧ S.DefinablyPreconnected A := by
  rw [IsConnected, S.isPreconnected_iff_definablyPreconnected hA]

end OMinStructure

end LeanOMIN
