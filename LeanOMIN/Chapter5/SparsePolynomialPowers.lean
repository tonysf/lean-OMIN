import LeanOMIN.Ominimal.OrderedOperations
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Set

namespace LeanOMIN

/-- In a structure defining the exponential, its inverse is definable on the
positive half-line. -/
theorem OMinStructure.definableMap_log_of_exp (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) :
    S.DefinableMap (Ioi 0) Real.log := by
  have hSwap := S.definableMap_prodMk (S.definableMap_prod_snd ℝ ℝ) (S.definableMap_prod_fst ℝ ℝ)
  have hG : DefinableSetOf S.Definable (rawGraph (univ : Set ℝ) Real.exp) := hExp
  have h := S.definable_preimageOn hSwap hG
  change DefinableSetOf S.Definable (rawGraph (Ioi 0) Real.log)
  convert h using 1
  ext p
  simp only [rawGraph, mem_setOf_eq, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨hp, hlog⟩
    rw [hlog, Real.exp_log hp]
  · intro hp
    rw [hp, Real.log_exp]
    exact ⟨Real.exp_pos _, rfl⟩

/-- Nonnegative bases with positive real exponents give a definable real
power map in a structure defining the exponential. -/
theorem OMinStructure.definableMap_rpow_of_exp (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) {X : Type} [RnEncoding X]
    {D : Set X} (hD : DefinableSetOf S.Definable D) {f q : X → ℝ}
    (hf : S.DefinableMap D f) (hq : S.DefinableMap D q)
    (hf0 : ∀ x ∈ D, 0 ≤ f x) (hq0 : ∀ x ∈ D, 0 < q x) :
    S.DefinableMap D (fun x => f x ^ q x) := by
  let Dpos := {x ∈ D | 0 < f x}
  let Dzero := {x ∈ D | f x = 0}
  have hZero : S.DefinableMap D (fun _ => (0 : ℝ)) := S.definable_const D 0 hD
  have hDpos : DefinableSetOf S.Definable Dpos := S.definable_lt_of_definableMaps hZero hf
  have hDzero : DefinableSetOf S.Definable Dzero := S.definable_eq_of_definableMaps hf hZero
  have hSub : Dpos ⊆ D := fun _ hx => hx.1
  have hFlog : S.DefinableMap Dpos (fun x => Real.log (f x)) := S.definable_comp
    (S.definable_restrict hSub hDpos hf) (S.definableMap_log_of_exp hExp) (fun _ hx => hx.2)
  have hProduct := OMinStructure.definableMap_mul hFlog (S.definable_restrict hSub hDpos hq)
  have hPos : S.DefinableMap Dpos (fun x => Real.exp (Real.log (f x) * q x)) :=
    S.definable_comp (g := Real.exp) hProduct hExp (mapsTo_univ _ _)
  have hGpos : DefinableSetOf S.Definable
      (rawGraph Dpos (fun x => Real.exp (Real.log (f x) * q x))) := hPos
  have hGzero : DefinableSetOf S.Definable (rawGraph Dzero (fun _ => (0 : ℝ))) :=
    S.definable_const Dzero 0 hDzero
  have hG : DefinableSetOf S.Definable
      (rawGraph Dpos (fun x => Real.exp (Real.log (f x) * q x)) ∪
        rawGraph Dzero (fun _ => (0 : ℝ))) := S.definable_union hGpos hGzero
  change DefinableSetOf S.Definable (rawGraph D (fun x => f x ^ q x))
  convert hG using 1
  ext p
  rcases p with ⟨x, y⟩
  change (x ∈ D ∧ y = f x ^ q x) ↔
    ((x ∈ D ∧ 0 < f x) ∧ y = Real.exp (Real.log (f x) * q x)) ∨
      ((x ∈ D ∧ f x = 0) ∧ y = 0)
  constructor
  · rintro ⟨hx, rfl⟩
    by_cases hp : 0 < f x
    · exact Or.inl ⟨⟨hx, hp⟩, Real.rpow_def_of_pos hp _⟩
    · have he := le_antisymm (le_of_not_gt hp) (hf0 x hx)
      exact Or.inr ⟨⟨hx, he⟩, by rw [he, Real.zero_rpow (hq0 x hx).ne']⟩
  · rintro (⟨⟨hx, hp⟩, rfl⟩ | ⟨⟨hx, he⟩, rfl⟩)
    · exact ⟨hx, (Real.rpow_def_of_pos hp _).symm⟩
    · exact ⟨hx, by rw [he, Real.zero_rpow (hq0 x hx).ne']⟩

/-- The two-sided power used for sparse monomials. The interpolation in the
exponent parameter makes the family continuous also at exponent zero. -/
noncomputable def signedSparsePower (x l s : ℝ) : ℝ :=
  let w := min (max l 0) 1
  let q := max l 1
  1 - w + w * ((max x 0) ^ q + s * (max (-x) 0) ^ q)

theorem OMinStructure.definableMap_signedSparsePower (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) {X : Type} [RnEncoding X]
    {D : Set X} (hD : DefinableSetOf S.Definable D) {x l s : X → ℝ}
    (hx : S.DefinableMap D x) (hl : S.DefinableMap D l) (hs : S.DefinableMap D s) :
    S.DefinableMap D (fun p => signedSparsePower (x p) (l p) (s p)) := by
  have hZero : S.DefinableMap D (fun _ => (0 : ℝ)) := S.definable_const D 0 hD
  have hOne : S.DefinableMap D (fun _ => (1 : ℝ)) := S.definable_const D 1 hD
  have hw := S.definableMap_min hD (S.definableMap_max hD hl hZero) hOne
  have hq := S.definableMap_max hD hl hOne
  have hq0 (p : X) (_ : p ∈ D) : 0 < max (l p) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hPos := S.definableMap_rpow_of_exp hExp hD (S.definableMap_max hD hx hZero) hq
    (fun p _ => le_max_right (x p) 0) hq0
  have hNeg := S.definableMap_rpow_of_exp hExp hD
    (S.definableMap_max hD (OMinStructure.definableMap_neg hx) hZero) hq
    (fun p _ => le_max_right (-x p) 0) hq0
  exact OMinStructure.definableMap_add (OMinStructure.definableMap_sub hOne hw)
    (OMinStructure.definableMap_mul hw (OMinStructure.definableMap_add hPos (OMinStructure.definableMap_mul hs hNeg)))

theorem continuous_signedSparsePower {X : Type*} [TopologicalSpace X] {x l s : X → ℝ}
    (hx : Continuous x) (hl : Continuous l) (hs : Continuous s) :
    Continuous (fun p => signedSparsePower (x p) (l p) (s p)) := by
  have hZero : Continuous (fun _ : X => (0 : ℝ)) := continuous_const
  have hw := (hl.max hZero).min (continuous_const : Continuous fun _ : X => (1 : ℝ))
  have hq := hl.max (continuous_const : Continuous fun _ : X => (1 : ℝ))
  have hq0 (p : X) : 0 < max (l p) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hPos := (hx.max hZero).rpow hq (fun p => Or.inr (hq0 p))
  have hNeg := (hx.neg.max hZero).rpow hq (fun p => Or.inr (hq0 p))
  exact (continuous_const.sub hw).add (hw.mul (hPos.add (hs.mul hNeg)))

@[simp] theorem signedSparsePower_natCast (x : ℝ) (j : ℕ) :
    signedSparsePower x (j : ℝ) ((-1 : ℝ) ^ j) = x ^ j := by
  by_cases hj : j = 0
  · subst j
    simp [signedSparsePower]
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  unfold signedSparsePower
  rw [max_eq_left (le_trans zero_le_one hj'), min_eq_right hj', max_eq_left hj']
  simp only [sub_self, one_mul, zero_add, Real.rpow_natCast]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero_pow hj, mul_zero, add_zero]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [max_eq_right hx, max_eq_left hnx, zero_pow hj, zero_add, ← mul_pow]
    simp

end LeanOMIN
