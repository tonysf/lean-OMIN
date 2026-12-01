import LeanOMIN.Chapter2.SplitStacks
import LeanOMIN.Chapter6.SmoothCells

namespace LeanOMIN

open Set

private theorem exists_splitSmoothGraphCell {S : OMinStructure} {m k : ℕ}
    {C : CellOf S.Definable m} (hC : IsSmoothCylindricalCell S k C)
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap C.carrier f) (hs : ContDiffOnCell S k C f) :
    ∃ c : SplitCellOf S.Definable m 1, IsSmoothCylindricalCell S k c.core ∧
      ∀ x t, Fin.append x (scalarToRn1 t) ∈ c.core.carrier ↔ x ∈ C.carrier ∧ t = f x := by
  have hg := OMinStructure.definableMap_scalarToRn1_iff.mpr hf
  have hgs := hs.scalarToRn1
  refine ⟨SplitCellOf.graph C hg hgs.continuousOn, .graph hC hg hgs, ?_⟩
  intro x t
  change Fin.append x (scalarToRn1 t) ∈ graphCell C.carrier (fun y => scalarToRn1 (f y)) ↔
    x ∈ C.carrier ∧ t = f x
  rw [fin_append_mem_graphCell]
  exact and_congr_right (fun _ => realEquivRn1.injective.eq_iff)

private def lastLowerCut {r : ℕ} (i : Fin (r + 1)) (h : 0 < i.val) : Fin r :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem above_cut_iff {r : ℕ} {i : Fin (r + 1)} {f : Fin r → ℝ}
    (hf : Monotone f) (hi : 0 < i.val) (t : ℝ) :
    (∀ j : Fin r, j.val < i.val → f j < t) ↔ f (lastLowerCut i hi) < t := by
  constructor
  · intro h
    exact h (lastLowerCut i hi) (show i.val - 1 < i.val by omega)
  · intro h j hj
    have hle : j ≤ lastLowerCut i hi := show j.val ≤ i.val - 1 by omega
    exact (hf hle).trans_lt h

private theorem below_cut_iff {r : ℕ} {i : Fin (r + 1)} {f : Fin r → ℝ}
    (hf : Monotone f) (hi : i.val < r) (t : ℝ) :
    (∀ j : Fin r, i.val ≤ j.val → t < f j) ↔ t < f ⟨i.val, hi⟩ :=
  ⟨fun h => h ⟨i.val, hi⟩ le_rfl, fun h _ hj => h.trans_le (hf hj)⟩

private theorem exists_splitSmoothGapCell {S : OMinStructure} [DefinableRealField S] {m k r : ℕ}
    {C : CellOf S.Definable m} (hC : IsSmoothCylindricalCell S k C) {f : Fin r → Rn m → ℝ}
    (hf : ∀ j, S.DefinableScalarMap C.carrier (f j)) (hs : ∀ j, ContDiffOnCell S k C (f j))
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x)) (i : Fin (r + 1)) :
    ∃ c : SplitCellOf S.Definable m 1, IsSmoothCylindricalCell S k c.core ∧
      ∀ x t, Fin.append x (scalarToRn1 t) ∈ c.core.carrier ↔
        x ∈ C.carrier ∧ t ∈ cutGap (fun j => f j x) i := by
  by_cases hL : 0 < i.val <;> by_cases hR : i.val < r
  · let l := lastLowerCut i hL
    let u : Fin r := ⟨i.val, hR⟩
    have hlu : l < u := show i.val - 1 < i.val by omega
    have hlt : ∀ x ∈ C.carrier, f l x < f u x := fun x hx => hmono x hx hlu
    refine ⟨SplitCellOf.boundedBand C (hf l) (hf u) (hs l).continuousOn (hs u).continuousOn hlt,
      .boundedBand hC (hf l) (hf u) (hs l) (hs u) hlt, ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ boundedBand C.carrier (f l) (f u) ↔ _
    rw [fin_append_mem_boundedBand]
    exact and_congr_right fun hx => and_congr
      (above_cut_iff (hmono x hx).monotone hL t).symm (below_cut_iff (hmono x hx).monotone hR t).symm
  · let l := lastLowerCut i hL
    refine ⟨SplitCellOf.halfInfiniteBand C (hf l) (hs l).continuousOn, .halfInfiniteBand hC (hf l) (hs l), ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ halfInfiniteBand C.carrier (f l) ↔ _
    rw [fin_append_mem_halfInfiniteBand]
    refine and_congr_right fun hx => ?_
    have hl := above_cut_iff (hmono x hx).monotone hL t
    exact ⟨fun h => ⟨hl.mpr h, fun j hj => by have := j.isLt; omega⟩, fun h => hl.mp h.1⟩
  · let u : Fin r := ⟨i.val, hR⟩
    refine ⟨SplitCellOf.belowBand C (hf u) (hs u).continuousOn, .belowBand hC (hf u) (hs u), ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ belowBand C.carrier (f u) ↔ _
    rw [fin_append_mem_belowBand]
    refine and_congr_right fun hx => ?_
    have hu := below_cut_iff (hmono x hx).monotone hR t
    exact ⟨fun h => ⟨fun j hj => by omega, hu.mpr h⟩, fun h => hu.mp h.2⟩
  · refine ⟨SplitCellOf.fullBand C, .fullBand hC, ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ fullBand C.carrier ↔ _
    rw [fin_append_mem_fullBand]
    exact ⟨fun hx => ⟨hx, fun j hj => by omega, fun j hj => by have := j.isLt; omega⟩, And.left⟩

/-- Strictly ordered intrinsically smooth sections yield a smooth stack with
the same split selectors and exact fiber descriptions as a continuous stack. -/
theorem SplitStack.exists_smooth_ofCuts {S : OMinStructure} [DefinableRealField S] {m k r : ℕ}
    {C : CellOf S.Definable m} {f : Fin r → Rn m → ℝ} (hC : IsSmoothCylindricalCell S k C)
    (hf : ∀ i, S.DefinableScalarMap C.carrier (f i)) (hs : ∀ i, ContDiffOnCell S k C (f i))
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x)) :
    ∃ D : SplitStack C f, ∀ c ∈ D.cells, IsSmoothCylindricalCell S k c.core := by
  classical
  choose graphs hGraph hGraphMem using fun i => exists_splitSmoothGraphCell hC (hf i) (hs i)
  choose gaps hGap hGapMem using exists_splitSmoothGapCell hC hf hs hmono
  let D : SplitStack C f :=
    ⟨graphs, gaps, fun i => (hGraph i).toCylindrical, fun i => (hGap i).toCylindrical, hGraphMem, hGapMem⟩
  refine ⟨D, ?_⟩
  intro c hc
  rcases D.mem_cells_iff.mp hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hGraph i
  · exact hGap i

end LeanOMIN
