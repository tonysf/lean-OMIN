import LeanOMIN.Ominimal.LinearAlgebra
import LeanOMIN.Ominimal.ProductMaps

open Set

namespace LeanOMIN

theorem continuous_dotProduct_rn (n : ℕ) :
    Continuous (fun p : Rn n × Rn n => dotProduct p.1 p.2) := by
  unfold dotProduct
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

namespace OMinStructure

/-- In a definable family, failure of a dot-product identity in a
definable relation is a definable relation. -/
theorem definable_pairing_failure (S : OMinStructure) {X : Type} [RnEncoding X] {n : ℕ}
    {A : Set X} {C : Set (Rn n × Rn n)} {x w : X → Rn n} {a : X → ℝ}
    (hA : DefinableSetOf S.Definable A) (hC : DefinableSetOf S.Definable C)
    (hx : S.DefinableMap A x) (hw : S.DefinableMap A w) (ha : S.DefinableMap A a) :
    DefinableSetOf S.Definable {p : X × Rn n | p.1 ∈ A ∧ (x p.1, p.2) ∈ C ∧ a p.1 ≠ dotProduct p.2 (w p.1)} := by
  let Q : Set (X × Rn n) := {p | p.1 ∈ A}
  have hFirst := S.definableMap_prod_fst X (Rn n)
  have hSecond := S.definableMap_prod_snd X (Rn n)
  have hQ : DefinableSetOf S.Definable Q := by
    simpa only [Q, mem_univ, true_and] using S.definable_preimageOn hFirst hA
  have hp := S.definable_restrict (subset_univ Q) hQ hFirst
  have hv := S.definable_restrict (subset_univ Q) hQ hSecond
  have hPoint := S.definable_comp hp hx (fun _ hp => hp)
  have hPair := definableMap_dotProduct hQ hv (S.definable_comp hp hw (fun _ hp => hp))
  have hScalar := S.definable_comp hp ha (fun _ hp => hp)
  have hIn := S.definable_preimageOn (S.definableMap_prodMk hPoint hv) hC
  have hEq := S.definable_eq_of_definableMaps hScalar hPair
  have he : {p : X × Rn n | p.1 ∈ A ∧ (x p.1, p.2) ∈ C ∧ a p.1 ≠ dotProduct p.2 (w p.1)} =
      {p ∈ Q | (x p.1, p.2) ∈ C} ∩ {p ∈ Q | a p.1 = dotProduct p.2 (w p.1)}ᶜ := by
    ext p
    simp only [Q, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    tauto
  rw [he]
  exact S.definable_inter hIn (S.definable_compl hEq)

end OMinStructure
end LeanOMIN
