import LeanOMIN.Chapter2.FiberFrontier
import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter5.DefinableTypes
import LeanOMIN.Ominimal.ProductMaps

/-!
# Lifting a type by a positive infinitesimal

Coste, Exercise 5.2. A set in the extended space belongs to the lifted
type if its vertical fiber contains a right-hand neighborhood of zero
for a large set of base points.
-/

open Set Function

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {m : ℕ} {B C : Set (Rn (m + 1))}

private def positiveWidthRelation (B : Set (Rn (m + 1))) : Set (Rn m × ℝ) :=
  {p | 0 < p.2 ∧ Ioo 0 p.2 ⊆ realFiber B p.1}

/-- Base points at which the fiber contains a nonempty interval immediately
to the right of zero. -/
def positiveGermBase (B : Set (Rn (m + 1))) : Set (Rn m) :=
  {x | ∃ r : ℝ, (x, r) ∈ positiveWidthRelation B}

private theorem definable_positiveWidthRelation (S : OMinStructure) (hB : S.Definable B) :
    DefinableSetOf S.Definable (positiveWidthRelation B) := by
  let P := Rn m × ℝ
  let W := P × ℝ
  let Bad (p : P) := ∃ t ∈ Ioo 0 p.2, t ∉ realFiber B p.1
  have hr : S.DefinableMap (univ : Set P) Prod.snd := S.definableMap_prod_snd _ _
  have hp := S.definableMap_prod_fst P ℝ
  have ht := S.definableMap_prod_snd P ℝ
  have hx : S.DefinableMap (univ : Set W) (fun p => p.1.1) :=
    S.definable_comp hp (S.definableMap_prod_fst _ _) (mapsTo_univ _ _)
  have hr' : S.DefinableMap (univ : Set W) (fun p => p.1.2) :=
    S.definable_comp hp hr (mapsTo_univ _ _)
  have hPos : DefinableSetOf S.Definable {p : W | 0 < p.2} := by
    simpa only [mem_univ, true_and] using
      S.definable_lt_of_definableMaps (S.definable_const (univ : Set W) (0 : ℝ) S.definable_univ) ht
  have hLt : DefinableSetOf S.Definable {p : W | p.2 < p.1.2} := by
    simpa only [mem_univ, true_and] using S.definable_lt_of_definableMaps ht hr'
  have hOutside : DefinableSetOf S.Definable {p : W | p.2 ∉ realFiber B p.1.1} := by
    simpa only [mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hx ht) (definable_realFiberRelation (S.definable_compl hB))
  have hInterval : DefinableSetOf S.Definable {p : W | p.2 ∈ Ioo 0 p.1.2} :=
    S.definable_inter hPos hLt
  have hBadRelation : DefinableSetOf S.Definable {p : W | p.2 ∈ Ioo 0 p.1.2 ∧ p.2 ∉ realFiber B p.1.1} :=
    S.definable_inter hInterval hOutside
  have hBad : DefinableSetOf S.Definable {p : P | Bad p} :=
    S.definable_existsLast (P := fun (p : P) (t : ℝ) => t ∈ Ioo 0 p.2 ∧ t ∉ realFiber B p.1)
      hBadRelation
  have hGood : DefinableSetOf S.Definable {p : P | Ioo 0 p.2 ⊆ realFiber B p.1} := by
    have hEq : {p : P | Ioo 0 p.2 ⊆ realFiber B p.1} = {p : P | Bad p}ᶜ := by
      ext p
      constructor
      · rintro h ⟨t, ht, hOutside'⟩
        exact hOutside' (h ht)
      · intro h t ht
        by_contra hn
        exact h ⟨t, ht, hn⟩
    rw [hEq, DefinableSetOf, encodeSet, preimage_compl]
    exact S.definable_compl hBad
  have hPositiveWidth : DefinableSetOf S.Definable {p : P | 0 < p.2} := by
    simpa only [mem_univ, true_and] using
      S.definable_lt_of_definableMaps (S.definable_const (univ : Set P) (0 : ℝ) S.definable_univ) hr
  exact S.definable_inter hPositiveWidth hGood

theorem definable_positiveGermBase (S : OMinStructure) (hB : S.Definable B) :
    S.Definable (positiveGermBase B) :=
  S.definable_existsLast (P := fun x r => (x, r) ∈ positiveWidthRelation B)
    (definable_positiveWidthRelation S hB)

@[simp] theorem positiveGermBase_univ :
    positiveGermBase (univ : Set (Rn (m + 1))) = (univ : Set (Rn m)) := by
  ext x
  refine ⟨fun _ => mem_univ _, fun _ => ⟨1, zero_lt_one, ?_⟩⟩
  intro t _
  exact mem_univ _

@[simp] theorem positiveGermBase_empty :
    positiveGermBase (∅ : Set (Rn (m + 1))) = (∅ : Set (Rn m)) := by
  ext x
  constructor
  · rintro ⟨r, hr, hR⟩
    exact hR (show r / 2 ∈ Ioo 0 r from ⟨half_pos hr, half_lt_self hr⟩)
  · intro h
    exact h.elim

@[simp] theorem positiveGermBase_inter (B C : Set (Rn (m + 1))) :
    positiveGermBase (B ∩ C) = positiveGermBase B ∩ positiveGermBase C := by
  ext x
  constructor
  · rintro ⟨r, hr, hR⟩
    exact ⟨⟨r, hr, fun t ht => (hR ht).1⟩, ⟨r, hr, fun t ht => (hR ht).2⟩⟩
  · rintro ⟨⟨r, hr, hR⟩, ⟨s, hs, hS⟩⟩
    exact ⟨min r s, lt_min hr hs, fun t ht =>
      ⟨hR ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, hS ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩

theorem positiveGermBase_compl (S : OMinStructure) (hB : S.Definable B) :
    positiveGermBase Bᶜ = (positiveGermBase B)ᶜ := by
  ext x
  constructor
  · intro hComp hOrig
    have hInter : x ∈ positiveGermBase (B ∩ Bᶜ) := by
      rw [positiveGermBase_inter]
      exact ⟨hOrig, hComp⟩
    simpa only [inter_compl_self, positiveGermBase_empty] using hInter
  · intro hNot
    obtain ⟨a, r, hZero, hAvoid⟩ := exists_Ioo_disjoint_sdiff_singleton_of_finite
      (S.finiteFrontierReal (S.definableRealFiber hB x)) 0
    have hDisjoint : Disjoint (Ioo 0 r) (frontier (realFiber B x)) := by
      apply disjoint_left.mpr
      intro t ht hFrontier
      exact disjoint_left.mp hAvoid ⟨hZero.1.trans ht.1, ht.2⟩
        ⟨hFrontier, fun h => ht.1.ne' (mem_singleton_iff.mp h)⟩
    rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hDisjoint with hIn | hOut
    · exact (hNot ⟨r, hZero.2, hIn⟩).elim
    · exact ⟨r, hZero.2, hOut⟩

/-- Coste's lift `α↑` by a positive infinitesimal as the last coordinate. -/
noncomputable def positiveInfinitesimalLift (p : DefinableType S m) : DefinableType S (m + 1) := by
  classical
  refine ⟨fun A => decide (p.large (positiveGermBase A.val)), ?_, ?_, ?_⟩
  · change decide (p.large (positiveGermBase (univ : Set (Rn (m + 1))))) = true
    simp only [positiveGermBase_univ, decide_eq_true_eq]
    exact p.large_univ
  · intro A
    change decide (p.large (positiveGermBase A.valᶜ)) = !decide (p.large (positiveGermBase A.val))
    rw [positiveGermBase_compl S A.property, p.large_compl_iff (definable_positiveGermBase S A.property)]
    by_cases h : p.large (positiveGermBase A.val) <;> simp [h]
  · intro A B
    change decide (p.large (positiveGermBase (A.val ∩ B.val))) =
      (decide (p.large (positiveGermBase A.val)) && decide (p.large (positiveGermBase B.val)))
    rw [positiveGermBase_inter, p.large_inter_iff (definable_positiveGermBase S A.property)
      (definable_positiveGermBase S B.property)]
    by_cases hA : p.large (positiveGermBase A.val) <;>
      by_cases hB : p.large (positiveGermBase B.val) <;> simp [hA, hB]

theorem positiveInfinitesimalLift_large_iff (p : DefinableType S m) (hB : S.Definable B) :
    p.positiveInfinitesimalLift.large B ↔ p.large (positiveGermBase B) := by
  classical
  rw [p.positiveInfinitesimalLift.large_iff_val hB]
  change decide (p.large (positiveGermBase B)) = true ↔ _
  exact decide_eq_true_iff

private theorem exists_definable_positive_width (S : OMinStructure) (hB : S.Definable B) :
    ∃ r : Rn m → ℝ, S.DefinableMap (positiveGermBase B) r ∧
      ∀ x ∈ positiveGermBase B, (x, r x) ∈ positiveWidthRelation B :=
  S.definableChoiceOn (definable_positiveGermBase S hB)
    (definable_positiveWidthRelation S hB) (fun _ hx => hx)

/-- Coste, Exercise 5.2. The lift is generated by positive bands over
large definable base sets. -/
theorem positiveInfinitesimalLift_large_iff_exists_band (p : DefinableType S m) (hB : S.Definable B) :
    p.positiveInfinitesimalLift.large B ↔ ∃ (A : Set (Rn m)) (r : Rn m → ℝ),
      p.large A ∧ S.DefinableMap A r ∧ (∀ x ∈ A, 0 < r x) ∧ boundedBand A (fun _ => 0) r ⊆ B := by
  rw [p.positiveInfinitesimalLift_large_iff hB]
  constructor
  · intro hLarge
    obtain ⟨r, hr, hChoice⟩ := exists_definable_positive_width S hB
    refine ⟨positiveGermBase B, r, hLarge, hr, fun x hx => (hChoice x hx).1, ?_⟩
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv m 1).symm.surjective z
    rw [splitAtEquiv_symm_apply, ← scalarToRn1_rn1ToScalar y] at hz ⊢
    obtain ⟨hx, hPos, hLt⟩ := fin_append_mem_boundedBand.mp hz
    exact (hChoice x hx).2 ⟨hPos, hLt⟩
  · rintro ⟨A, r, hA, _, hPos, hSub⟩
    refine p.large_mono hA ?_ (definable_positiveGermBase S hB)
    intro x hx
    exact ⟨r x, hPos x hx, fun t ht => hSub (fin_append_mem_boundedBand.mpr ⟨hx, ht.1, ht.2⟩)⟩

end LeanOMIN.DefinableType
