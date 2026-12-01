import LeanOMIN.Chapter1.OrderedEndpoints
import LeanOMIN.Chapter2.CylindricalCells
import LeanOMIN.Chapter2.Monotonicity
import LeanOMIN.Chapter2.Subdivision

open Set

namespace LeanOMIN

-- The two tails precede the subdivision points and gaps.
private abbrev LineIndex (n : ℕ) := Bool ⊕ (Fin (n + 2) ⊕ Fin (n + 1))

private def linePiece {a b : ℝ} (D : RealSubdivision a b) : LineIndex D.n → Set ℝ
  | .inl false => Iio a
  | .inl true => Ioi b
  | .inr (.inl i) => {D.point i}
  | .inr (.inr i) => D.gap i

private theorem breakpoint_mem_Icc {a b : ℝ} (D : RealSubdivision a b) {t : ℝ}
    (ht : t ∈ (D.breakpoints : Set ℝ)) : t ∈ Icc a b := by
  obtain ⟨i, rfl⟩ := D.mem_breakpoints_iff.mp ht
  exact ⟨by simpa only [D.point_zero] using D.point.monotone (Fin.zero_le i),
    by simpa only [D.point_last] using D.point.monotone (Fin.le_last i)⟩

private theorem middlePiece_subset_Icc {a b : ℝ} (D : RealSubdivision a b)
    (i : Fin (D.n + 2) ⊕ Fin (D.n + 1)) : linePiece D (.inr i) ⊆ Icc a b := by
  rcases i with i | i
  · intro t ht
    change t = D.point i at ht
    exact breakpoint_mem_Icc D (D.mem_breakpoints_iff.mpr ⟨i, ht.symm⟩)
  · exact (D.gap_subset_Ioo i).trans Ioo_subset_Icc_self

private theorem linePiece_cover {a b : ℝ} (D : RealSubdivision a b) (t : ℝ) :
    ∃ i, t ∈ linePiece D i := by
  by_cases ha : t < a
  · exact ⟨.inl false, ha⟩
  by_cases hb : b < t
  · exact ⟨.inl true, hb⟩
  by_cases ht : t ∈ (D.breakpoints : Set ℝ)
  · obtain ⟨i, hi⟩ := D.mem_breakpoints_iff.mp ht
    exact ⟨.inr (.inl i), hi.symm⟩
  have hta : a < t := by
    refine (le_of_not_gt ha).lt_of_ne ?_
    intro heq
    exact ht (D.mem_breakpoints_iff.mpr ⟨0, D.point_zero.trans heq⟩)
  have htb : t < b := by
    refine (le_of_not_gt hb).lt_of_ne ?_
    intro heq
    exact ht (D.mem_breakpoints_iff.mpr ⟨Fin.last _, D.point_last.trans heq.symm⟩)
  obtain ⟨i, hi⟩ := D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints ⟨hta, htb⟩ ht
  exact ⟨.inr (.inr i), hi⟩

private theorem tail_disjoint_Icc {a b : ℝ} (D : RealSubdivision a b) (i : Bool) :
    Disjoint (linePiece D (.inl i)) (Icc a b) := by
  apply Set.disjoint_left.mpr
  intro t ht htb
  cases i
  · exact (not_lt_of_ge htb.1) ht
  · exact (not_lt_of_ge htb.2) ht

private theorem linePiece_disjoint {a b : ℝ} (hab : a < b) (D : RealSubdivision a b)
    {i j : LineIndex D.n} (hij : i ≠ j) : Disjoint (linePiece D i) (linePiece D j) := by
  rcases i with i | i <;> rcases j with j | j
  · cases i <;> cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hl hr => (not_lt_of_ge hab.le) (hr.trans hl)
    · exact Set.disjoint_left.mpr fun _ hr hl => (not_lt_of_ge hab.le) (hr.trans hl)
    · exact (hij rfl).elim
  · exact (tail_disjoint_Icc D i).mono_right (middlePiece_subset_Icc D j)
  · exact ((tail_disjoint_Icc D j).mono_right (middlePiece_subset_Icc D i)).symm
  · rcases i with i | i <;> rcases j with j | j
    · apply Set.disjoint_left.mpr
      intro t hi hj
      apply hij
      have he : i = j := D.point.injective (hi.symm.trans hj)
      rw [he]
    · exact Set.disjoint_left.mpr fun t hi hj =>
        D.not_mem_breakpoints_of_mem_gap j hj (D.mem_breakpoints_iff.mpr ⟨i, hi.symm⟩)
    · exact Set.disjoint_left.mpr fun t hi hj =>
        D.not_mem_breakpoints_of_mem_gap i hi (D.mem_breakpoints_iff.mpr ⟨j, hj.symm⟩)
    · exact D.disjoint_gap fun e => hij (by rw [e])

private theorem linePiece_adapted {a b : ℝ} (D : RealSubdivision a b)
    {A : Set ℝ} (hF : frontier A ⊆ (D.breakpoints : Set ℝ)) (i : LineIndex D.n) :
    linePiece D i ⊆ A ∨ linePiece D i ⊆ Aᶜ := by
  rcases i with i | i
  · have hdis : Disjoint (linePiece D (.inl i)) (frontier A) :=
      (tail_disjoint_Icc D i).mono_right (fun _ hx => breakpoint_mem_Icc D (hF hx))
    cases i
    · exact isPreconnected_subset_or_subset_compl_of_disjoint_frontier isPreconnected_Iio hdis
    · exact isPreconnected_subset_or_subset_compl_of_disjoint_frontier isPreconnected_Ioi hdis
  · rcases i with i | i
    · by_cases hi : D.point i ∈ A
      · exact Or.inl (singleton_subset_iff.mpr hi)
      · exact Or.inr (singleton_subset_iff.mpr hi)
    · exact Ioo_subset_or_subset_compl_of_disjoint_frontier
        ((D.gap_disjoint_breakpoints i).mono_right hF)

private theorem exists_subdivision_of_finite_subset (F : Set ℝ) (hF : F.Finite) :
    ∃ a b : ℝ, a < b ∧ ∃ D : RealSubdivision a b, F ⊆ (D.breakpoints : Set ℝ) := by
  obtain ⟨l, hl⟩ := hF.bddBelow
  obtain ⟨u, hu⟩ := hF.bddAbove
  let a := l - 1
  let b := max l u + 1
  have hab : a < b := by
    dsimp [a, b]
    linarith [le_max_left l u]
  have hFinterval : (hF.toFinset : Set ℝ) ⊆ Ioo a b := by
    intro t ht
    have htF : t ∈ F := by simpa using ht
    exact ⟨(sub_lt_self l one_pos).trans_le (hl htF),
      (hu htF).trans_lt ((le_max_right l u).trans_lt (lt_add_one _))⟩
  let D := subdivisionOfFinset hab hF.toFinset hFinterval
  have hFbreak : F ⊆ (D.breakpoints : Set ℝ) := by
    intro t ht
    simp [D, ht]
  exact ⟨a, b, hab, D, hFbreak⟩

private theorem mem_foldr_union_iff {α : Type*} (sets : List (Set α)) (x : α) :
    x ∈ sets.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ sets, x ∈ A := by
  induction sets with
  | nil => simp
  | cons A sets ih => simp [ih]

/-- A set with finite frontier in the real line is a finite union of points
and open intervals, allowing unbounded intervals. -/
theorem isFiniteUnionOfIntervalsAndPoints_of_finite_frontier {A : Set ℝ}
    (hA : (frontier A).Finite) : IsFiniteUnionOfIntervalsAndPoints A := by
  classical
  obtain ⟨a, b, _, D, hFront⟩ := exists_subdivision_of_finite_subset _ hA
  let indices := Finset.univ.filter (fun i : LineIndex D.n => linePiece D i ⊆ A)
  let pieces := indices.toList.map (linePiece D)
  have hPieces (B : Set ℝ) : B ∈ pieces ↔ ∃ i : LineIndex D.n, linePiece D i ⊆ A ∧ linePiece D i = B := by
    simp [pieces, indices]
  refine ⟨pieces, ?_, ?_⟩
  · ext t
    rw [mem_foldr_union_iff]
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := linePiece_cover D t
      rcases linePiece_adapted D hFront i with hSub | hSub
      · exact ⟨linePiece D i, (hPieces _).mpr ⟨i, hSub, rfl⟩, hi⟩
      · exact ((hSub hi) ht).elim
    · rintro ⟨B, hB, ht⟩
      obtain ⟨i, hi, rfl⟩ := (hPieces B).mp hB
      exact hi ht
  · intro B hB
    obtain ⟨i, _, rfl⟩ := (hPieces B).mp hB
    rcases i with t | (i | i)
    · cases t
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
    · exact Or.inl ⟨D.point i, rfl⟩
    · exact Or.inr (Or.inl ⟨D.point i.castSucc, D.point i.succ,
        D.point.strictMono (by change i.val < i.val + 1; omega), rfl⟩)

private noncomputable def lineCell (S : OMinStructure) {a b : ℝ} (D : RealSubdivision a b) :
    LineIndex D.n → CellOf S.Definable 1
  | .inl false => (CellOf.zero S).belowBand
      (S.definable_const _ a S.definable_univ) continuousOn_const
  | .inl true => (CellOf.zero S).halfInfiniteBand
      (S.definable_const _ b S.definable_univ) continuousOn_const
  | .inr (.inl i) => (CellOf.zero S).graph
      (S.definable_const _ (scalarToRn1 (D.point i)) S.definable_univ) continuousOn_const
  | .inr (.inr i) => (CellOf.zero S).boundedBand
      (S.definable_const _ (D.point i.castSucc) S.definable_univ)
      (S.definable_const _ (D.point i.succ) S.definable_univ)
      continuousOn_const continuousOn_const (fun _ _ => D.point.strictMono i.castSucc_lt_succ)

private theorem lineCell_cylindrical (S : OMinStructure) {a b : ℝ} (D : RealSubdivision a b)
    (i : LineIndex D.n) : IsCylindricalCell S (lineCell S D i) := by
  rcases i with i | (i | i)
  · cases i
    · exact .belowBand .zero (S.definable_const _ a S.definable_univ) continuousOn_const
    · exact .halfInfiniteBand .zero (S.definable_const _ b S.definable_univ) continuousOn_const
  · exact .graph .zero (S.definable_const _ (scalarToRn1 (D.point i)) S.definable_univ)
      continuousOn_const
  · exact .boundedBand .zero
      (S.definable_const _ (D.point i.castSucc) S.definable_univ)
      (S.definable_const _ (D.point i.succ) S.definable_univ)
      continuousOn_const continuousOn_const (fun _ _ => D.point.strictMono i.castSucc_lt_succ)

private theorem mem_lineCell_iff (S : OMinStructure) {a b : ℝ} (D : RealSubdivision a b)
    (i : LineIndex D.n) (z : Rn 1) :
    z ∈ (lineCell S D i).carrier ↔ rn1ToScalar z ∈ linePiece D i := by
  let base : Rn 0 := Fin.elim0
  let t := rn1ToScalar z
  have hz : Fin.append base (scalarToRn1 t) = z := by
    simp [Fin.append_left_nil _ _ rfl, t]
  conv_lhs => rw [← hz]
  rcases i with i | (i | i)
  · cases i
    · change Fin.append base (scalarToRn1 t) ∈ belowBand (CellOf.zero S).carrier (fun _ => a) ↔ t < a
      simp [CellOf.zero]
    · change Fin.append base (scalarToRn1 t) ∈ halfInfiniteBand (CellOf.zero S).carrier (fun _ => b) ↔ b < t
      simp [CellOf.zero]
  · change Fin.append base (scalarToRn1 t) ∈ graphCell (CellOf.zero S).carrier
      (fun _ => scalarToRn1 (D.point i)) ↔ t = D.point i
    rw [fin_append_mem_graphCell]
    exact ⟨fun h => congrArg rn1ToScalar h.2, fun h => ⟨mem_univ _, congrArg scalarToRn1 h⟩⟩
  · change Fin.append base (scalarToRn1 t) ∈ boundedBand (CellOf.zero S).carrier
      (fun _ => D.point i.castSucc) (fun _ => D.point i.succ) ↔ t ∈ D.gap i
    simp [CellOf.zero, RealSubdivision.gap]

/-- In ambient dimension one, a common subdivision at all frontiers gives a
cylindrical cell decomposition adapted to any finite list of definable sets. -/
theorem OMinStructure.cellDecomposition_one (S : OMinStructure) (sets : List (Set (Rn 1)))
    (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ D : CdcdOf S.Definable 1, D.AdaptedTo sets ∧ ∀ c ∈ D.cells, IsCylindricalCell S c := by
  classical
  let R (A : Set (Rn 1)) : Set ℝ := scalarToRn1 ⁻¹' A
  have hR (A : Set (Rn 1)) (hA : S.Definable A) : DefinableSetOf S.Definable (R A) := by
    change S.Definable (encodeSet ℝ (R A))
    convert hA using 1
    ext z
    rw [mem_encodeSet_real]
    simp [R]
  let F : Set ℝ := ⋃ A ∈ (↑sets.toFinset : Set (Set (Rn 1))), frontier (R A)
  have hF : F.Finite := (Finset.finite_toSet sets.toFinset).biUnion fun A hA =>
    S.finiteFrontierReal (hR A (hsets A (by simpa using hA)))
  obtain ⟨a, b, hab, D, hFbreak⟩ := exists_subdivision_of_finite_subset F hF
  let indices := (Finset.univ : Finset (LineIndex D.n)).toList
  let result : CdcdOf S.Definable 1 := {
    cells := indices.map (lineCell S D)
    cover := by
      intro z
      obtain ⟨i, hi⟩ := linePiece_cover D (rn1ToScalar z)
      exact ⟨lineCell S D i, List.mem_map.mpr ⟨i, by simp [indices], rfl⟩,
        (mem_lineCell_iff S D i z).mpr hi⟩
    disjoint := by
      apply List.pairwise_map.mpr
      have hn : indices.Pairwise (· ≠ ·) := Finset.nodup_toList _
      exact hn.imp fun hij => Set.disjoint_left.mpr fun z hi hj =>
        Set.disjoint_left.mp (linePiece_disjoint hab D hij) ((mem_lineCell_iff S D _ z).mp hi)
          ((mem_lineCell_iff S D _ z).mp hj) }
  refine ⟨result, ?_, ?_⟩
  · intro A hA c hc
    change c ∈ indices.map (lineCell S D) at hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    have hFront : frontier (R A) ⊆ (D.breakpoints : Set ℝ) := by
      intro t ht
      apply hFbreak
      exact mem_iUnion.mpr ⟨A, mem_iUnion.mpr ⟨by simpa using hA, ht⟩⟩
    rcases linePiece_adapted D hFront i with hsub | hsub
    · left
      intro z hz
      simpa [R] using hsub ((mem_lineCell_iff S D i z).mp hz)
    · right
      refine Set.disjoint_left.mpr fun z hz hza => ?_
      have h := hsub ((mem_lineCell_iff S D i z).mp hz)
      exact h (by simpa [R] using hza)
  · intro c hc
    change c ∈ indices.map (lineCell S D) at hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    exact lineCell_cylindrical S D i

end LeanOMIN
