import LeanOMIN.Chapter3.DimensionValue
import LeanOMIN.Ominimal.Topology

open Set

namespace LeanOMIN.OMinStructure

/-- Full-dimensional cells of a decomposition adapted to `A` avoid its frontier. -/
theorem interior_frontier_eq_empty (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) : interior (frontier A) = ∅ := by
  by_contra h
  obtain ⟨D, hadapt, hCells, _⟩ := S.hasSharedPrefixCellDecomposition n [A] (by simpa using hA)
  obtain ⟨x, hx, c, hc, hdim, hxc⟩ := dense_iff_inter_open.mp (D.dense_fullDimension hCells)
    (interior (frontier A)) isOpen_interior (nonempty_iff_ne_empty.mpr h)
  have hfront : x ∈ frontier A := interior_subset hx
  have hopen := (hCells c hc).isOpen_iff_dimension_eq.mpr hdim
  rcases hadapt A (by simp) c hc with hsub | hdis
  · exact hfront.2 (interior_maximal hsub hopen hxc)
  · obtain ⟨y, hyc, hyA⟩ := mem_closure_iff_nhds.mp hfront.1 c.carrier (hopen.mem_nhds hxc)
    exact disjoint_left.mp hdis hyc hyA

/-- The frontier of a definable set has dimension smaller than its ambient space. -/
theorem dim_frontier_lt_ambient (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) : S.dim (frontier A) < (n : WithBot ℕ) :=
  (dim_lt_ambient_iff (S.definableFrontier hA)).mpr (S.interior_frontier_eq_empty hA)

/-- The closure remainder has smaller dimension than a definable set with nonempty interior. -/
theorem dim_closure_diff_lt_of_interior_nonempty (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hInt : (interior A).Nonempty) : S.dim (closure A \ A) < S.dim A := by
  rw [(dim_eq_ambient_iff hA).mpr hInt]
  have hsub : closure A \ A ⊆ frontier A := fun _ hx => ⟨hx.1, fun h => hx.2 (interior_subset h)⟩
  exact lt_of_le_of_lt (dim_mono hsub) (S.dim_frontier_lt_ambient hA)

end LeanOMIN.OMinStructure
