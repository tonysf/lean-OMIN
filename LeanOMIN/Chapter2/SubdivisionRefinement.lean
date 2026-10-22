import LeanOMIN.Chapter2.Subdivision

open Set

namespace LeanOMIN

namespace RealSubdivision

/-- Every gap of a subdivision refining `D` is contained in a gap of `D`. -/
theorem exists_gap_superset_of_breakpoints_subset
    (D E : RealSubdivision a b)
    (hDE : (D.breakpoints : Set ℝ) ⊆ (E.breakpoints : Set ℝ))
    (i : Fin (E.n + 1)) :
    ∃ j : Fin (D.n + 1), E.gap i ⊆ D.gap j := by
  rcases E.gap_nonempty i with ⟨x, hxE⟩
  have hxDnot : x ∉ (D.breakpoints : Set ℝ) := by
    intro hxD
    exact E.not_mem_breakpoints_of_mem_gap i hxE (hDE hxD)
  rcases D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints
      (E.gap_subset_Ioo i hxE) hxDnot with ⟨j, hxD⟩
  refine ⟨j, ?_⟩
  intro y hyE
  constructor
  · by_contra hy
    have hy_le : y ≤ D.point j.castSucc := le_of_not_gt hy
    have hpoint_gap : D.point j.castSucc ∈ E.gap i :=
      ⟨lt_of_lt_of_le hyE.1 hy_le, lt_trans hxD.1 hxE.2⟩
    have hpoint_D : D.point j.castSucc ∈ (D.breakpoints : Set ℝ) :=
      D.mem_breakpoints_iff.2 ⟨j.castSucc, rfl⟩
    exact E.not_mem_breakpoints_of_mem_gap i hpoint_gap (hDE hpoint_D)
  · by_contra hy
    have hpoint_le : D.point j.succ ≤ y := le_of_not_gt hy
    have hpoint_gap : D.point j.succ ∈ E.gap i :=
      ⟨lt_trans hxE.1 hxD.2, lt_of_le_of_lt hpoint_le hyE.2⟩
    have hpoint_D : D.point j.succ ∈ (D.breakpoints : Set ℝ) :=
      D.mem_breakpoints_iff.2 ⟨j.succ, rfl⟩
    exact E.not_mem_breakpoints_of_mem_gap i hpoint_gap (hDE hpoint_D)

end RealSubdivision

end LeanOMIN
