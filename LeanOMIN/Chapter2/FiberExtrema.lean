import LeanOMIN.Chapter2.FiberImage
import LeanOMIN.Chapter2.UniformFiniteness
import LeanOMIN.Ominimal.RealField

open Set

namespace LeanOMIN.OMinStructure

/-- Select the least element of each nonempty finite fiber, using its zero-based rank. -/
theorem definableFiberMin (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (hfin : ∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    ∃ f : Rn m → ℝ, S.DefinableMap (prefixProjection m 1 A) f ∧
      ∀ x ∈ prefixProjection m 1 A, IsLeast {t : ℝ | Fin.append x (scalarToRn1 t) ∈ A} (f x) := by
  have hdom : orderedFiberDomain A 0 = prefixProjection m 1 A := by
    ext x
    let F := {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}
    letI : Finite F := hfin x
    rw [mem_orderedFiberDomain_iff_card (hfin x), Finite.card_pos_iff]
    change Nonempty F ↔ ∃ t : Rn 1, Fin.append x t ∈ A
    constructor
    · rintro ⟨t⟩
      exact ⟨scalarToRn1 t, t.property⟩
    · rintro ⟨t, ht⟩
      rw [← scalarToRn1_rn1ToScalar t] at ht
      exact ⟨⟨rn1ToScalar t, ht⟩⟩
  rw [← hdom]
  refine ⟨orderedFiberFunction A 0, definable_orderedFiberFunction hA hfin 0, ?_⟩
  intro x hx
  have hgraph := orderedFiberFunction_mem_graph hx
  refine ⟨hgraph.1, ?_⟩
  intro t ht
  apply le_of_not_gt
  intro hlt
  apply hgraph.2.2
  apply fin_append_mem_fiberHasAtLeastBelow.mpr
  refine ⟨fun _ => t, ?_, fun _ => ⟨ht, hlt⟩⟩
  intro a b hab
  have hab' : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
  exact (hab'.not_lt hab).elim

/-- Select the greatest element of each nonempty finite fiber by reflecting the height. -/
theorem definableFiberMax (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (hfin : ∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    ∃ f : Rn m → ℝ, S.DefinableMap (prefixProjection m 1 A) f ∧
      ∀ x ∈ prefixProjection m 1 A, IsGreatest {t : ℝ | Fin.append x (scalarToRn1 t) ∈ A} (f x) := by
  let μ : ℝ → ℝ := fun t => -t
  have hμ : S.DefinableMap (Set.univ : Set ℝ) μ := by
    simpa only [μ, neg_one_mul, add_zero] using S.definableRealAffine (-1) 0
  have hinj : Function.Injective μ := neg_injective
  have hfinite x := (fiberImage_finite_iff hinj (A := A) x).2 (hfin x)
  obtain ⟨f, hf, hleast⟩ := S.definableFiberMin (S.definableFiberImage hA hμ) hfinite
  rw [prefixProjection_fiberImage] at hf hleast
  refine ⟨fun x => -f x, definableMap_neg hf, ?_⟩
  intro x hx
  obtain ⟨s, hs, heq⟩ := fin_append_mem_fiberImage.mp (hleast x hx).1
  have hs' : s = -f x := by simpa only [μ, neg_neg] using congrArg Neg.neg heq
  refine ⟨by simpa only [hs'] using hs, ?_⟩
  intro t ht
  have ht' : Fin.append x (scalarToRn1 (-t)) ∈ fiberImage A μ :=
    fin_append_mem_fiberImage.mpr ⟨t, ht, rfl⟩
  simpa only [neg_neg] using neg_le_neg ((hleast x hx).2 ht')

end LeanOMIN.OMinStructure
