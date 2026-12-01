import LeanOMIN.Chapter2.FiberStacks

open Set

namespace LeanOMIN

/-- A definable continuous scalar section gives a split graph cell over its base. -/
theorem exists_splitGraphCell {S : OMinStructure} {m : ℕ}
    (C : CellOf S.Definable m) (hC : IsCylindricalCell S C)
    {f : Rn m → ℝ} (hf : S.DefinableScalarMap C.carrier f)
    (hcont : ContinuousOn f C.carrier) :
    ∃ c : SplitCellOf S.Definable m 1, IsCylindricalCell S c.core ∧
      ∀ x t, Fin.append x (scalarToRn1 t) ∈ c.core.carrier ↔ x ∈ C.carrier ∧ t = f x := by
  have hg := OMinStructure.definableMap_scalarToRn1_iff.mpr hf
  have hscalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
  have hgc : ContinuousOn (fun x => scalarToRn1 (f x)) C.carrier :=
    hscalar.comp_continuousOn hcont
  refine ⟨SplitCellOf.graph C hg hgc, IsCylindricalCell.graph hC hg hgc, ?_⟩
  intro x t
  change Fin.append x (scalarToRn1 t) ∈ graphCell C.carrier (fun y => scalarToRn1 (f y)) ↔
    x ∈ C.carrier ∧ t = f x
  rw [fin_append_mem_graphCell]
  refine and_congr_right fun _ => ⟨fun h => ?_, congrArg scalarToRn1⟩
  exact congrArg rn1ToScalar h

private def lowerCutIndex {k : ℕ} (i : Fin (k + 1)) (h : 0 < i.val) : Fin k :=
  ⟨i.val - 1, by have hi := i.isLt; omega⟩

private theorem above_cuts_iff {k : ℕ} {i : Fin (k + 1)} {f : Fin k → ℝ}
    (hmono : StrictMono f) (hi : 0 < i.val) (t : ℝ) :
    (∀ j : Fin k, j.val < i.val → f j < t) ↔ f (lowerCutIndex i hi) < t := by
  constructor
  · intro h
    apply h
    change i.val - 1 < i.val
    omega
  · intro h j hj
    have hle : j ≤ lowerCutIndex i hi := by
      change j.val ≤ i.val - 1
      omega
    exact (hmono.monotone hle).trans_lt h

private theorem below_cuts_iff {k : ℕ} {i : Fin (k + 1)} {f : Fin k → ℝ}
    (hmono : StrictMono f) (hi : i.val < k) (t : ℝ) :
    (∀ j : Fin k, i.val ≤ j.val → t < f j) ↔ t < f ⟨i.val, hi⟩ := by
  constructor
  · intro h
    exact h ⟨i.val, hi⟩ le_rfl
  · intro h j hj
    exact h.trans_le (hmono.monotone hj)

/-- Each gap of strictly ordered definable continuous sections gives a split band cell.
The first and last gaps are unbounded, and the empty family of cuts gives the full band. -/
theorem exists_splitGapCell {S : OMinStructure} [DefinableRealField S] {m : ℕ}
    (C : CellOf S.Definable m) (hC : IsCylindricalCell S C)
    {k : ℕ} {f : Fin k → Rn m → ℝ}
    (hf : ∀ j, S.DefinableScalarMap C.carrier (f j))
    (hcont : ∀ j, ContinuousOn (f j) C.carrier)
    (hmono : ∀ x ∈ C.carrier, StrictMono (fun j => f j x)) (i : Fin (k + 1)) :
    ∃ c : SplitCellOf S.Definable m 1, IsCylindricalCell S c.core ∧
      ∀ x t, Fin.append x (scalarToRn1 t) ∈ c.core.carrier ↔
        x ∈ C.carrier ∧ t ∈ cutGap (fun j => f j x) i := by
  by_cases hL : 0 < i.val <;> by_cases hR : i.val < k
  · let l := lowerCutIndex i hL
    let r : Fin k := ⟨i.val, hR⟩
    have hlr : l < r := by
      change i.val - 1 < i.val
      omega
    have hlt : ∀ x ∈ C.carrier, f l x < f r x := fun x hx => hmono x hx hlr
    refine ⟨SplitCellOf.boundedBand C (hf l) (hf r) (hcont l) (hcont r) hlt,
      IsCylindricalCell.boundedBand hC (hf l) (hf r) (hcont l) (hcont r) hlt, ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ boundedBand C.carrier (f l) (f r) ↔ _
    rw [fin_append_mem_boundedBand]
    exact and_congr_right fun hx =>
      and_congr (above_cuts_iff (hmono x hx) hL t).symm (below_cuts_iff (hmono x hx) hR t).symm
  · let l := lowerCutIndex i hL
    refine ⟨SplitCellOf.halfInfiniteBand C (hf l) (hcont l),
      IsCylindricalCell.halfInfiniteBand hC (hf l) (hcont l), ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ halfInfiniteBand C.carrier (f l) ↔ _
    rw [fin_append_mem_halfInfiniteBand]
    apply and_congr_right
    intro hx
    have hl := above_cuts_iff (hmono x hx) hL t
    exact ⟨fun h => ⟨hl.mpr h, fun j hj => by have hj' := j.isLt; omega⟩, fun h => hl.mp h.1⟩
  · let r : Fin k := ⟨i.val, hR⟩
    refine ⟨SplitCellOf.belowBand C (hf r) (hcont r),
      IsCylindricalCell.belowBand hC (hf r) (hcont r), ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ belowBand C.carrier (f r) ↔ _
    rw [fin_append_mem_belowBand]
    apply and_congr_right
    intro hx
    have hr := below_cuts_iff (hmono x hx) hR t
    exact ⟨fun h => ⟨fun j hj => by omega, hr.mpr h⟩, fun h => hr.mp h.2⟩
  · refine ⟨SplitCellOf.fullBand C, IsCylindricalCell.fullBand hC, ?_⟩
    intro x t
    change Fin.append x (scalarToRn1 t) ∈ fullBand C.carrier ↔ _
    rw [fin_append_mem_fullBand]
    exact ⟨fun hx => ⟨hx, fun j hj => by omega, fun j hj => by have hj' := j.isLt; omega⟩,
      And.left⟩

end LeanOMIN
