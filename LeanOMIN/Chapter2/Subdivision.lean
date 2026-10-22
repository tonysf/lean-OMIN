import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Lean.Elab.Tactic.Omega

open Set

namespace LeanOMIN

/-- A finite subdivision of `Ioo a b`. The field `n` is the number of interior
breakpoints, so there are `n + 1` open gaps. -/
structure RealSubdivision (a b : ℝ) where
  n : ℕ
  point : Fin (n + 2) ↪o ℝ
  point_zero : point 0 = a
  point_last : point (Fin.last (n + 1)) = b

namespace RealSubdivision

/-- The open interval between two consecutive subdivision points. -/
def gap (D : RealSubdivision a b) (i : Fin (D.n + 1)) : Set ℝ :=
  Set.Ioo (D.point i.castSucc) (D.point i.succ)

/-- All subdivision points, including the two endpoints. -/
def breakpoints (D : RealSubdivision a b) : Finset ℝ :=
  Finset.univ.map D.point.toEmbedding

@[simp]
theorem mem_breakpoints_iff (D : RealSubdivision a b) {x : ℝ} :
    x ∈ (D.breakpoints : Set ℝ) ↔ ∃ i, D.point i = x := by
  simp [breakpoints]

end RealSubdivision

private theorem augmentedBreakpoints_card {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) :
    (insert a (insert b F)).card = F.card + 2 := by
  have haF : a ∉ F := by
    intro ha
    exact (lt_irrefl a) (hF ha).1
  have hbF : b ∉ F := by
    intro hb
    exact (lt_irrefl b) (hF hb).2
  simp [haF, hbF, hab.ne]

private theorem augmentedBreakpoints_min {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) :
    (insert a (insert b F)).min' (by simp) = a := by
  let s : Finset ℝ := insert a (insert b F)
  have hsNonempty : s.Nonempty := ⟨a, by simp [s]⟩
  apply (s.min'_eq_iff hsNonempty a).2
  refine ⟨by simp [s], ?_⟩
  intro x hx
  simp only [s, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hxF
  · exact le_rfl
  · exact hab.le
  · exact (hF hxF).1.le

private theorem augmentedBreakpoints_max {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) :
    (insert a (insert b F)).max' (by simp) = b := by
  let s : Finset ℝ := insert a (insert b F)
  have hsNonempty : s.Nonempty := ⟨a, by simp [s]⟩
  apply (s.max'_eq_iff hsNonempty b).2
  refine ⟨by simp [s], ?_⟩
  intro x hx
  simp only [s, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hxF
  · exact hab.le
  · exact le_rfl
  · exact (hF hxF).2.le

/-- Enumerate a finite subset of `Ioo a b`, together with the endpoints, in increasing order. -/
noncomputable def subdivisionOfFinset {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) : RealSubdivision a b where
  n := F.card
  point := (insert a (insert b F)).orderEmbOfFin
    (augmentedBreakpoints_card hab F hF)
  point_zero := by
    simpa using (Finset.orderEmbOfFin_zero
      (augmentedBreakpoints_card hab F hF) (by omega)).trans
      (augmentedBreakpoints_min hab F hF)
  point_last := by
    simpa using (Finset.orderEmbOfFin_last
      (augmentedBreakpoints_card hab F hF) (by omega)).trans
      (augmentedBreakpoints_max hab F hF)

namespace RealSubdivision

@[simp]
theorem n_subdivisionOfFinset {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) :
    (subdivisionOfFinset hab F hF).n = F.card := by
  rfl

@[simp]
theorem breakpoints_subdivisionOfFinset {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (hF : (F : Set ℝ) ⊆ Set.Ioo a b) :
    (subdivisionOfFinset hab F hF).breakpoints = insert a (insert b F) := by
  classical
  change
    Finset.univ.map
      ((insert a (insert b F)).orderEmbOfFin
        (augmentedBreakpoints_card hab F hF)).toEmbedding =
      insert a (insert b F)
  exact Finset.map_orderEmbOfFin_univ _ _

theorem gap_nonempty (D : RealSubdivision a b) (i : Fin (D.n + 1)) :
    (D.gap i).Nonempty :=
  Set.nonempty_Ioo.2 (D.point.strictMono i.castSucc_lt_succ)

theorem gap_subset_Ioo (D : RealSubdivision a b) (i : Fin (D.n + 1)) :
    D.gap i ⊆ Set.Ioo a b := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← D.point_zero]
    exact lt_of_le_of_lt (D.point.monotone (Fin.zero_le _)) hx.1
  · rw [← D.point_last]
    exact lt_of_lt_of_le hx.2 (D.point.monotone (Fin.le_last _))

theorem not_mem_breakpoints_of_mem_gap (D : RealSubdivision a b)
    (i : Fin (D.n + 1)) {x : ℝ} (hx : x ∈ D.gap i) :
    x ∉ (D.breakpoints : Set ℝ) := by
  intro hxbreak
  rcases (D.mem_breakpoints_iff).1 hxbreak with ⟨j, hj⟩
  rw [← hj] at hx
  have hleft : i.castSucc < j := D.point.lt_iff_lt.mp hx.1
  have hright : j < i.succ := D.point.lt_iff_lt.mp hx.2
  exact (not_lt_of_ge (Fin.castSucc_lt_iff_succ_le.mp hleft)) hright

theorem exists_mem_gap_of_mem_Ioo_not_mem_breakpoints
    (D : RealSubdivision a b) {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hxbreak : x ∉ (D.breakpoints : Set ℝ)) :
    ∃ i : Fin (D.n + 1), x ∈ D.gap i := by
  have hb : b ∈ D.breakpoints := by
    apply (D.mem_breakpoints_iff).2
    exact ⟨Fin.last (D.n + 1), D.point_last⟩
  obtain ⟨r, hrbreak, hxr, hrmin⟩ :=
    Finset.exists_next_right (s := D.breakpoints) ⟨b, hb, hx.2⟩
  rcases (D.mem_breakpoints_iff).1 hrbreak with ⟨j, hj⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [D.point_zero] at hj
    rw [← hj] at hxr
    exact (not_lt_of_ge hx.1.le) hxr
  let i : Fin (D.n + 1) := j.pred hj0
  have hsucc : i.succ = j := by
    simp [i, Fin.succ_pred]
  have hright : x < D.point i.succ := by
    rw [hsucc, hj]
    exact hxr
  have hipbreak : D.point i.castSucc ∈ D.breakpoints := by
    apply (D.mem_breakpoints_iff).2
    exact ⟨i.castSucc, rfl⟩
  have hip_ne : D.point i.castSucc ≠ x := by
    intro hEq
    apply hxbreak
    rwa [← hEq]
  have hleft : D.point i.castSucc < x := by
    rcases lt_or_gt_of_ne hip_ne with hlt | hgt
    · exact hlt
    · exfalso
      have hidx : i.castSucc < j := by
        dsimp [i]
        exact Fin.castSucc_pred_lt hj0
      have hpr : D.point i.castSucc < r := by
        rw [← hj]
        exact D.point.strictMono hidx
      exact (not_le_of_gt hpr) (hrmin _ hipbreak hgt)
  exact ⟨i, hleft, hright⟩

theorem mem_diff_breakpoints_iff_exists_mem_gap
    (D : RealSubdivision a b) {x : ℝ} :
    x ∈ Set.Ioo a b \ (D.breakpoints : Set ℝ) ↔
      ∃ i : Fin (D.n + 1), x ∈ D.gap i := by
  constructor
  · intro hx
    exact D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints hx.1 hx.2
  · rintro ⟨i, hi⟩
    exact ⟨D.gap_subset_Ioo i hi, D.not_mem_breakpoints_of_mem_gap i hi⟩

theorem gap_disjoint_breakpoints (D : RealSubdivision a b) (i : Fin (D.n + 1)) :
    Disjoint (D.gap i) (D.breakpoints : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hxgap hxbreak
  exact D.not_mem_breakpoints_of_mem_gap i hxgap hxbreak

theorem disjoint_gap (D : RealSubdivision a b) {i j : Fin (D.n + 1)} (hij : i ≠ j) :
    Disjoint (D.gap i) (D.gap j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hpoints : D.point i.succ ≤ D.point j.castSucc :=
      D.point.monotone (Fin.succ_le_castSucc_iff.2 hij)
    exact (lt_irrefl x) (lt_trans (lt_of_lt_of_le hxi.2 hpoints) hxj.1)
  · have hpoints : D.point j.succ ≤ D.point i.castSucc :=
      D.point.monotone (Fin.succ_le_castSucc_iff.2 hji)
    exact (lt_irrefl x) (lt_trans (lt_of_lt_of_le hxj.2 hpoints) hxi.1)

theorem iUnion_gap_eq (D : RealSubdivision a b) :
    (⋃ i, D.gap i) = Set.Ioo a b \ (D.breakpoints : Set ℝ) := by
  ext x
  simpa only [Set.mem_iUnion] using
    (D.mem_diff_breakpoints_iff_exists_mem_gap (x := x)).symm

end RealSubdivision

/-- A finite set can be avoided by a nontrivial open subinterval. -/
theorem exists_Ioo_subset_diff_finite {a b : ℝ} {F : Set ℝ}
    (hab : a < b) (hF : F.Finite) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b \ F := by
  have hgood : (Set.Ioo a b \ F).Infinite := (Set.Ioo_infinite hab).diff hF
  rcases hgood.nonempty with ⟨x, hx⟩
  have hopen : IsOpen (Set.Ioo a b \ F) := by
    simpa only [diff_eq] using isOpen_Ioo.inter hF.isClosed.isOpen_compl
  rcases mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hx) with
    ⟨u, v, hxuv, huv⟩
  exact ⟨u, v, lt_trans hxuv.1 hxuv.2, huv⟩

/-- A preconnected set covered by three pairwise-disjoint open sets lies in one of them. -/
theorem isPreconnected_subset_one_of_three {X : Type*} [TopologicalSpace X]
    {s u v w : Set X} (hs : IsPreconnected s)
    (hu : IsOpen u) (hv : IsOpen v) (hw : IsOpen w)
    (huv : Disjoint u v) (huw : Disjoint u w) (hvw : Disjoint v w)
    (hcover : s ⊆ u ∪ v ∪ w) :
    s ⊆ u ∨ s ⊆ v ∨ s ⊆ w := by
  have hu_vw : Disjoint u (v ∪ w) := by
    rw [Set.disjoint_left]
    intro x hxu hxvw
    rcases hxvw with hxv | hxw
    · exact (Set.disjoint_left.1 huv) hxu hxv
    · exact (Set.disjoint_left.1 huw) hxu hxw
  have hcover' : s ⊆ u ∪ (v ∪ w) := by
    simpa [union_assoc] using hcover
  rcases hs.subset_or_subset hu (hv.union hw) hu_vw hcover' with hsu | hsvw
  · exact Or.inl hsu
  · exact Or.inr (hs.subset_or_subset hv hw hvw hsvw)

/-- Three-open-locus connectedness specialized to an open interval. -/
theorem Ioo_subset_one_of_three {X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X]
    {a b : X} {u v w : Set X}
    (hu : IsOpen u) (hv : IsOpen v) (hw : IsOpen w)
    (huv : Disjoint u v) (huw : Disjoint u w) (hvw : Disjoint v w)
    (hcover : Set.Ioo a b ⊆ u ∪ v ∪ w) :
    Set.Ioo a b ⊆ u ∨ Set.Ioo a b ⊆ v ∨ Set.Ioo a b ⊆ w :=
  isPreconnected_subset_one_of_three isPreconnected_Ioo hu hv hw huv huw hvw hcover

theorem RealSubdivision.gap_subset_one_of_three (D : RealSubdivision a b)
    (i : Fin (D.n + 1)) {u v w : Set ℝ}
    (hu : IsOpen u) (hv : IsOpen v) (hw : IsOpen w)
    (huv : Disjoint u v) (huw : Disjoint u w) (hvw : Disjoint v w)
    (hcover : D.gap i ⊆ u ∪ v ∪ w) :
    D.gap i ⊆ u ∨ D.gap i ⊆ v ∨ D.gap i ⊆ w := by
  simpa only [RealSubdivision.gap] using
    (Ioo_subset_one_of_three
      (a := D.point i.castSucc) (b := D.point i.succ)
      hu hv hw huv huw hvw hcover)

private theorem RealSubdivision.not_gap_subset_of_disjoint
    (D : RealSubdivision a b) (i : Fin (D.n + 1)) {u v : Set ℝ}
    (huv : Disjoint u v) (hu : D.gap i ⊆ u) :
    ¬ D.gap i ⊆ v := by
  intro hv
  rcases D.gap_nonempty i with ⟨x, hx⟩
  exact (Set.disjoint_left.1 huv) (hu hx) (hv hx)

/-- If three pairwise-disjoint open loci cover a gap, exactly one locus contains that gap. -/
theorem RealSubdivision.gap_subset_exactly_one_of_three (D : RealSubdivision a b)
    (i : Fin (D.n + 1)) {u v w : Set ℝ}
    (hu : IsOpen u) (hv : IsOpen v) (hw : IsOpen w)
    (huv : Disjoint u v) (huw : Disjoint u w) (hvw : Disjoint v w)
    (hcover : D.gap i ⊆ u ∪ v ∪ w) :
    (D.gap i ⊆ u ∧ ¬ D.gap i ⊆ v ∧ ¬ D.gap i ⊆ w) ∨
      (¬ D.gap i ⊆ u ∧ D.gap i ⊆ v ∧ ¬ D.gap i ⊆ w) ∨
      (¬ D.gap i ⊆ u ∧ ¬ D.gap i ⊆ v ∧ D.gap i ⊆ w) := by
  rcases D.gap_subset_one_of_three i hu hv hw huv huw hvw hcover with hU | hV | hW
  · exact Or.inl
      ⟨hU, D.not_gap_subset_of_disjoint i huv hU,
        D.not_gap_subset_of_disjoint i huw hU⟩
  · exact Or.inr <| Or.inl
      ⟨D.not_gap_subset_of_disjoint i huv.symm hV, hV,
        D.not_gap_subset_of_disjoint i hvw hV⟩
  · exact Or.inr <| Or.inr
      ⟨D.not_gap_subset_of_disjoint i huw.symm hW,
        D.not_gap_subset_of_disjoint i hvw.symm hW, hW⟩

end LeanOMIN
