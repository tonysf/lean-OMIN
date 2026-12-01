import LeanOMIN.Chapter2.OrderedCellDecomposition
import LeanOMIN.Chapter5.GenericFibers

/-!
# One-dimensional generic fibers

The ordered stack over a large base cell gives all the point and interval
pieces of its generic fiber. The cut functions are extended by zero to
choose representatives of the cut germs.
-/

open Set Filter

namespace LeanOMIN.DefinableGerm

variable {S : OMinStructure} {m : ℕ} {l : Filter (Rn m)}

/-- The generic fiber of a family of subsets of the line, in scalar coordinates. -/
def scalarGenericFiber (S : OMinStructure) (l : Filter (Rn m))
    (X : Set (Rn (m + 1))) : Set (DefinableGerm S l) :=
  (fun z (_ : Fin 1) => z) ⁻¹' genericFiber S l {p | Fin.append p.1 p.2 ∈ X}

theorem ofFun_mem_scalarGenericFiber_iff {X : Set (Rn (m + 1))} {f : Rn m → ℝ}
    (hf : S.DefinableMap univ f) :
    ofFun (l := l) f hf ∈ scalarGenericFiber S l X ↔
      ∀ᶠ t in l, Fin.append t (scalarToRn1 (f t)) ∈ X := by
  let g (t : Rn m) := scalarToRn1 (f t)
  have hg : S.DefinableMap univ g := OMinStructure.definableMap_scalarToRn1_iff.mpr hf
  change vectorOfFun g hg ∈ genericFiber S l {p | Fin.append p.1 p.2 ∈ X} ↔ _
  exact vectorOfFun_mem_genericFiber_iff hg

variable [DecidesDefinable S l]

private theorem exists_eventually_mem_cell (B : CdcdOf S.Definable m) :
    ∃ b : {b // b ∈ B.cells}, ∀ᶠ t in l, t ∈ b.val.carrier := by
  haveI : l.NeBot := DecidesDefinable.neBot (S := S)
  by_contra h
  have hAvoid (b : CellOf S.Definable m) (hb : b ∈ B.cells) :
      ∀ᶠ t in l, t ∉ b.carrier :=
    (DecidesDefinable.compl_mem_iff b.definable).mpr (fun hbLarge => h ⟨⟨b, hb⟩, hbLarge⟩)
  have hAll : ∀ᶠ t in l, ∀ b ∈ B.cells, t ∉ b.carrier :=
    (eventually_all_finite B.cells.finite_toSet).mpr hAvoid
  obtain ⟨t, h⟩ := hAll.exists
  obtain ⟨b, hb, ht⟩ := B.cover t
  exact h b hb ht

private theorem eventually_mem_cutGap_iff {k : ℕ} {f : Rn m → ℝ}
    (hf : S.DefinableMap univ f) {g : Fin k → Rn m → ℝ}
    (hg : ∀ i, S.DefinableMap univ (g i)) (j : Fin (k + 1)) :
    (∀ᶠ t in l, f t ∈ cutGap (fun i => g i t) j) ↔
      ofFun (l := l) f hf ∈ cutGap (fun i => ofFun (g i) (hg i)) j := by
  simp only [cutGap, mem_setOf_eq, eventually_and, eventually_all, ofFun_lt_iff]

/-- Each definable family has a generic fiber consisting of selected
cut points and open intervals between the ordered cuts, including the
unbounded intervals at the ends. -/
theorem exists_scalarGenericFiber_cuts {X : Set (Rn (m + 1))} (hX : S.Definable X) :
    ∃ (k : ℕ) (c : Fin k → DefinableGerm S l) (P : Set (Fin k)) (G : Set (Fin (k + 1))),
      StrictMono c ∧ scalarGenericFiber S l X = c '' P ∪ ⋃ j ∈ G, cutGap c j := by
  obtain ⟨D, B, k, f, U, hAdapt, hCells, hF, _, hStrict⟩ :=
    S.exists_orderedStackDecomposition [X] (by simpa using hX)
  obtain ⟨b, hLarge⟩ := exists_eventually_mem_cell (l := l) B
  let A := b.val.carrier
  let g (i : Fin (k b)) := piecewiseOn A (f b i) (fun _ => 0)
  have hg (i : Fin (k b)) : S.DefinableMap univ (g i) :=
    OMinStructure.definableMap_zeroExtend b.val.definable (hF b i)
  let c (i : Fin (k b)) : DefinableGerm S l := ofFun (g i) (hg i)
  have hAgree : ∀ᶠ t in l, t ∈ A ∧ ∀ i, g i t = f b i t :=
    hLarge.mono (fun _ h => ⟨h, fun _ => piecewiseOn_of_mem h⟩)
  have hc : StrictMono c := by
    intro i j hij
    apply ofFun_lt_iff.mpr
    filter_upwards [hAgree] with t ht
    rw [ht.2, ht.2]
    exact hStrict b t ht.1 hij
  let P : Set (Fin (k b)) := {i | ((U b).graph i).core.carrier ⊆ X}
  let G : Set (Fin (k b + 1)) := {j | ((U b).gap j).core.carrier ⊆ X}
  refine ⟨k b, c, P, G, hc, ?_⟩
  have hAdaptStack (d : SplitCellOf S.Definable m 1) (hd : d ∈ (U b).cells) :
      d.core.carrier ⊆ X ∨ Disjoint d.core.carrier X := by
    apply hAdapt X (by simp) d.core
    apply List.mem_map_of_mem
    rw [hCells]
    exact List.mem_flatMap.mpr ⟨b, by simp, hd⟩
  haveI : l.NeBot := DecidesDefinable.neBot (S := S)
  ext z
  obtain ⟨u, hu, rfl⟩ := exists_rep z
  rw [ofFun_mem_scalarGenericFiber_iff hu]
  have hGraph (i : Fin (k b)) : ofFun (l := l) u hu = c i ↔
      ∀ᶠ t in l, Fin.append t (scalarToRn1 (u t)) ∈ ((U b).graph i).core.carrier := by
    rw [ofFun_eq_iff]
    constructor
    · intro he
      filter_upwards [he, hAgree] with t ht htA
      exact ((U b).mem_graph _ _ _).mpr ⟨htA.1, ht.trans (htA.2 i)⟩
    · intro he
      filter_upwards [he, hAgree] with t ht htA
      exact (((U b).mem_graph _ _ _).mp ht).2.trans (htA.2 i).symm
  have hGap (j : Fin (k b + 1)) : ofFun (l := l) u hu ∈ cutGap c j ↔
      ∀ᶠ t in l, Fin.append t (scalarToRn1 (u t)) ∈ ((U b).gap j).core.carrier := by
    rw [← eventually_mem_cutGap_iff hu hg]
    constructor
    · intro he
      filter_upwards [he, hAgree] with t ht htA
      exact ((U b).mem_gap _ _ _).mpr ⟨htA.1, (funext htA.2) ▸ ht⟩
    · intro he
      filter_upwards [he, hAgree] with t ht htA
      exact (funext htA.2).symm ▸ (((U b).mem_gap _ _ _).mp ht).2
  constructor
  · intro hIn
    rcases mem_range_or_exists_mem_cutGap hc (ofFun (l := l) u hu) with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨i, ?_, hi⟩
      rcases hAdaptStack _ ((U b).mem_cells_iff.mpr (Or.inl ⟨i, rfl⟩)) with hSub | hDis
      · exact hSub
      · obtain ⟨t, htX, htG⟩ := (hIn.and ((hGraph i).mp hi.symm)).exists
        exact (Set.disjoint_left.mp hDis htG htX).elim
    · apply Or.inr
      rw [mem_iUnion₂]
      refine ⟨j, ?_, hj⟩
      rcases hAdaptStack _ ((U b).mem_cells_iff.mpr (Or.inr ⟨j, rfl⟩)) with hSub | hDis
      · exact hSub
      · obtain ⟨t, htX, htG⟩ := (hIn.and ((hGap j).mp hj)).exists
        exact (Set.disjoint_left.mp hDis htG htX).elim
  · rintro (⟨i, hi, he⟩ | hj)
    · exact ((hGraph i).mp he.symm).mono (fun _ ht => hi ht)
    · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hj
      exact ((hGap j).mp hz).mono (fun _ ht => hj ht)

end LeanOMIN.DefinableGerm
