import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Ominimal.LinearAlgebra
import LeanOMIN.Ominimal.ProductMaps

open Set Filter Topology

namespace LeanOMIN

theorem tendsto_of_dist_lt_rightParameter {Y : Type*} [PseudoMetricSpace Y]
    {b : ℝ} (hb : 0 < b) {F : ℝ → Y} {y : Y} (h : ∀ t ∈ Ioo 0 b, dist (F t) y < t) :
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb hε)] with t ht
  exact (h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).trans
    (ht.2.trans_le (min_le_right _ _))

namespace OMinStructure

/-- The closure of a definable subset of a product of coordinate spaces is definable. -/
theorem definableClosure_prod_rn (S : OMinStructure) {m n : ℕ} {C : Set (Rn m × Rn n)}
    (hC : DefinableSetOf S.Definable C) : DefinableSetOf S.Definable (closure C) := by
  let e := Fin.appendHomeomorph (X := ℝ) m n
  have he : e.toEquiv = RnEncoding.equiv (α := Rn m × Rn n) := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    change Fin.append x y = (splitAtEquiv m n).symm (x, y)
    exact (splitAtEquiv_symm_apply x y).symm
  have hEncode (T : Set (Rn m × Rn n)) :
      encodeSet (Rn m × Rn n) T = e.symm ⁻¹' T := by rw [encodeSet, ← he]; rfl
  change S.Definable (encodeSet (Rn m × Rn n) (closure C))
  rw [hEncode, e.symm.preimage_closure, ← hEncode]
  exact S.definableClosure hC

/-- A definable family of points in the closure of a definable relation has
definable approximants at any prescribed positive, definably varying tolerance. -/
theorem exists_definable_approximation_prod_of_mem_closure (S : OMinStructure) {X : Type} [RnEncoding X]
    {m n : ℕ} {A : Set X} {C : Set (Rn m × Rn n)} {x : X → Rn m} {v : X → Rn n} {r : X → ℝ}
    (hA : DefinableSetOf S.Definable A) (hC : DefinableSetOf S.Definable C)
    (hx : S.DefinableMap A x) (hv : S.DefinableMap A v) (hr : S.DefinableMap A r)
    (hPos : ∀ p ∈ A, 0 < r p) (hCl : ∀ p ∈ A, (x p, v p) ∈ closure C) :
    ∃ q : X → Rn m × Rn n, S.DefinableMap A q ∧ ∀ p ∈ A,
      q p ∈ C ∧ dist (q p).1 (x p) < r p ∧ dist (q p).2 (v p) < r p := by
  let Y := Rn m × Rn n
  let W : Set (X × Y) := {q | q.1 ∈ A}
  have hFirst := S.definableMap_prod_fst X Y
  have hSecond := S.definableMap_prod_snd X Y
  have hW : DefinableSetOf S.Definable W := by
    simpa only [W, mem_univ, true_and] using S.definable_preimageOn hFirst hA
  have hp := S.definable_restrict (subset_univ W) hW hFirst
  have hq := S.definable_restrict (subset_univ W) hW hSecond
  have hx' := S.definable_comp hp hx (fun _ h => h)
  have hv' := S.definable_comp hp hv (fun _ h => h)
  have hr' := S.definable_comp hp hr (fun _ h => h)
  have hq1 := S.definable_comp hq (S.definableMap_prod_fst (Rn m) (Rn n)) (mapsTo_univ _ _)
  have hq2 := S.definable_comp hq (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  have hDistX := S.definable_lt_of_definableMaps (definableMap_dist hq1 hx') hr'
  have hDistV := S.definable_lt_of_definableMaps (definableMap_dist hq2 hv') hr'
  have hG := S.definable_preimageOn hq hC
  let R : Set (X × Y) :=
    {p ∈ W | p.2 ∈ C} ∩ ({p ∈ W | dist p.2.1 (x p.1) < r p.1} ∩ {p ∈ W | dist p.2.2 (v p.1) < r p.1})
  have hR : DefinableSetOf S.Definable R :=
    S.definable_inter hG (S.definable_inter hDistX hDistV)
  have hExists (p : X) (hp : p ∈ A) : ∃ q : Y, (p, q) ∈ R := by
    obtain ⟨q, hqG, hClose⟩ := Metric.mem_closure_iff.mp (hCl p hp) _ (hPos p hp)
    rw [dist_comm, Prod.dist_eq] at hClose
    obtain ⟨hCloseX, hCloseV⟩ := max_lt_iff.mp hClose
    exact ⟨q, ⟨hp, hqG⟩, ⟨hp, hCloseX⟩, ⟨hp, hCloseV⟩⟩
  obtain ⟨q, hqDef, hqR⟩ := S.definableChoiceOn hA hR hExists
  exact ⟨q, hqDef, fun p hp => ⟨(hqR p hp).1.2, (hqR p hp).2.1.2, (hqR p hp).2.2.2⟩⟩

end OMinStructure
end LeanOMIN
