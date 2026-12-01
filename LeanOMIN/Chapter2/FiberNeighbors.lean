import LeanOMIN.Chapter2.BandCell
import LeanOMIN.Chapter2.FiberExtrema
import LeanOMIN.Chapter2.FiberFrontier

open Set

namespace LeanOMIN.OMinStructure

private theorem definable_piecewise_of_subset (S : OMinStructure) {m : ℕ}
    {B D : Set (Rn m)} {f g : Rn m → ℝ} (hB : S.Definable B)
    (hD : S.Definable D) (hDB : D ⊆ B) (hf : S.DefinableMap D f)
    (hg : S.DefinableMap B g) : S.DefinableMap B (piecewiseOn D f g) := by
  have hdiff : S.Definable (B \ D) := S.definable_inter hB (S.definable_compl hD)
  have hdis : Disjoint D (B \ D) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hcover : D ∪ (B \ D) = B := by
    ext x
    by_cases hx : x ∈ D
    · simp [hx, hDB hx]
    · simp [hx]
  rw [← hcover]
  exact S.definable_piecewise hdis hD hdiff hf
    (S.definable_restrict diff_subset hdiff hg)

private theorem finiteFiber_of_subset {m : ℕ} {A C : Set (Rn (m + 1))}
    (hCA : C ⊆ A) (x : Rn m) (hfin : Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ C} :=
  (show (realFiber A x).Finite from hfin).subset
    (show realFiber C x ⊆ realFiber A x from fun _ ht => hCA ht)

/-- The nearest finite-fiber values strictly below and above a definable height give
definable bounds for a gap around that height. When a side of the fiber is empty,
use the height minus or plus one on that side. -/
theorem definableFiberNeighbors (S : OMinStructure) {m : ℕ}
    {A : Set (Rn (m + 1))} {B : Set (Rn m)} {β : Rn m → ℝ}
    (hA : S.Definable A) (hB : S.Definable B) (hβ : S.DefinableMap B β)
    (hfin : ∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    ∃ lo hi : Rn m → ℝ, S.DefinableMap B lo ∧ S.DefinableMap B hi ∧
      ∀ x ∈ B, lo x < β x ∧ β x < hi x ∧
        ∀ t ∈ realFiber A x, t ≠ β x → t ≤ lo x ∨ hi x ≤ t := by
  let L := A ∩ belowBand B β
  let R := A ∩ halfInfiniteBand B β
  let DL := prefixProjection m 1 L
  let DR := prefixProjection m 1 R
  have hL : S.Definable L := S.definable_inter hA (definableBelowBand hβ)
  have hR : S.Definable R := S.definable_inter hA (definableHalfInfiniteBand hβ)
  have hDL : DL ⊆ B := by
    rintro x ⟨t, ht⟩
    rw [← scalarToRn1_rn1ToScalar t] at ht
    exact (fin_append_mem_belowBand.mp ht.2).1
  have hDR : DR ⊆ B := by
    rintro x ⟨t, ht⟩
    rw [← scalarToRn1_rn1ToScalar t] at ht
    exact (fin_append_mem_halfInfiniteBand.mp ht.2).1
  obtain ⟨f, hf, hmax⟩ := S.definableFiberMax hL (fun x => finiteFiber_of_subset inter_subset_left x (hfin x))
  obtain ⟨g, hg, hmin⟩ := S.definableFiberMin hR (fun x => finiteFiber_of_subset inter_subset_left x (hfin x))
  have hlo : S.DefinableMap B (fun x => β x - 1) := by
    simpa only [Function.comp_def, one_mul, sub_eq_add_neg] using
      S.definable_comp hβ (S.definableRealAffine 1 (-1)) (mapsTo_univ _ _)
  have hhi : S.DefinableMap B (fun x => β x + 1) := by
    simpa only [Function.comp_def, one_mul] using
      S.definable_comp hβ (S.definableRealAffine 1 1) (mapsTo_univ _ _)
  let lo := piecewiseOn DL f (fun x => β x - 1)
  let hi := piecewiseOn DR g (fun x => β x + 1)
  refine ⟨lo, hi,
    definable_piecewise_of_subset S hB (S.definable_projection hL) hDL hf hlo,
    definable_piecewise_of_subset S hB (S.definable_projection hR) hDR hg hhi, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · by_cases hxL : x ∈ DL
    · have hlt := (fin_append_mem_belowBand.mp (hmax x hxL).1.2).2
      simpa only [lo, piecewiseOn_of_mem hxL] using hlt
    · simpa only [lo, piecewiseOn_of_not_mem hxL] using sub_lt_self (β x) zero_lt_one
  · by_cases hxR : x ∈ DR
    · have hlt := (fin_append_mem_halfInfiniteBand.mp (hmin x hxR).1.2).2
      simpa only [hi, piecewiseOn_of_mem hxR] using hlt
    · simpa only [hi, piecewiseOn_of_not_mem hxR] using lt_add_of_pos_right (β x) zero_lt_one
  · intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htL : Fin.append x (scalarToRn1 t) ∈ L :=
        ⟨ht, fin_append_mem_belowBand.mpr ⟨hx, hlt⟩⟩
      have hxL : x ∈ DL := ⟨scalarToRn1 t, htL⟩
      exact Or.inl (by simpa only [lo, piecewiseOn_of_mem hxL] using (hmax x hxL).2 htL)
    · have htR : Fin.append x (scalarToRn1 t) ∈ R :=
        ⟨ht, fin_append_mem_halfInfiniteBand.mpr ⟨hx, hgt⟩⟩
      have hxR : x ∈ DR := ⟨scalarToRn1 t, htR⟩
      exact Or.inr (by simpa only [hi, piecewiseOn_of_mem hxR] using (hmin x hxR).2 htR)

end LeanOMIN.OMinStructure
