import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Chapter2.Chapter2Induction
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Connected.TotallyDisconnected

open Set Function

namespace LeanOMIN

namespace SplitCellOf

theorem continuousOn_selector_extend {S : OMinStructure} {m n : ℕ}
    (c : SplitCellOf S.Definable m n) (d : SplitCellOf S.Definable (m + n) 1)
    (hDomain : d.domain = c.core.carrier)
    (hc : ContinuousOn c.selector c.domain) (hd : ContinuousOn d.selector d.domain) :
    ContinuousOn (c.extend d hDomain).selector (c.extend d hDomain).domain := by
  have hAppend : ContinuousOn (fun x => Fin.append x (c.selector x)) c.domain :=
    (Fin.continuous_append m n).comp_continuousOn (continuousOn_id.prodMk hc)
  have hMap : MapsTo (fun x => Fin.append x (c.selector x)) c.domain d.domain := by
    rw [hDomain]
    exact fun _ hx => c.selector_mem hx
  exact (Fin.continuous_append n 1).comp_continuousOn (hc.prodMk (hd.comp hAppend hMap))

end SplitCellOf

/-- Cylindrical cells admit their split selectors continuously for every
trailing coordinate block. -/
theorem IsCylindricalCell.exists_continuous_splitCellOf {S : OMinStructure}
    {m n : ℕ} {c : CellOf S.Definable (m + n)} (hc : IsCylindricalCell S c) :
    ∃ C : SplitCellOf S.Definable m n, C.core = c ∧ ContinuousOn C.selector C.domain := by
  have hScalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
  induction n with
  | zero => exact ⟨SplitCellOf.ofCell c, rfl, continuousOn_const⟩
  | succ n ih =>
    cases hc with
    | @graph _ base hbase f hf hs =>
      obtain ⟨C, hC, hCont⟩ := ih hbase
      let D := SplitCellOf.graph base hf hs
      let hEq : D.domain = C.core.carrier := congrArg CellOf.carrier hC.symm
      exact ⟨C.extend D hEq, rfl, C.continuousOn_selector_extend D hEq hCont hs⟩
    | @boundedBand _ base hbase f g hf hg hfs hgs hlt =>
      obtain ⟨C, hC, hCont⟩ := ih hbase
      let D := SplitCellOf.boundedBand base hf hg hfs hgs hlt
      let hEq : D.domain = C.core.carrier := congrArg CellOf.carrier hC.symm
      exact ⟨C.extend D hEq, rfl, C.continuousOn_selector_extend D hEq hCont
        (hScalar.comp_continuousOn ((hfs.add hgs).div_const 2))⟩
    | @halfInfiniteBand _ base hbase f hf hs =>
      obtain ⟨C, hC, hCont⟩ := ih hbase
      let D := SplitCellOf.halfInfiniteBand base hf hs
      let hEq : D.domain = C.core.carrier := congrArg CellOf.carrier hC.symm
      exact ⟨C.extend D hEq, rfl, C.continuousOn_selector_extend D hEq hCont
        (hScalar.comp_continuousOn (hs.add continuousOn_const))⟩
    | @belowBand _ base hbase g hg hs =>
      obtain ⟨C, hC, hCont⟩ := ih hbase
      let D := SplitCellOf.belowBand base hg hs
      let hEq : D.domain = C.core.carrier := congrArg CellOf.carrier hC.symm
      exact ⟨C.extend D hEq, rfl, C.continuousOn_selector_extend D hEq hCont
        (hScalar.comp_continuousOn (hs.sub continuousOn_const))⟩
    | @fullBand _ base hbase =>
      obtain ⟨C, hC, hCont⟩ := ih hbase
      let D := SplitCellOf.fullBand base
      let hEq : D.domain = C.core.carrier := congrArg CellOf.carrier hC.symm
      exact ⟨C.extend D hEq, rfl, C.continuousOn_selector_extend D hEq hCont continuousOn_const⟩

private theorem cell_isPreconnected {S : OMinStructure} {n : ℕ} (C : CellOf S.Definable n) :
    IsPreconnected C.carrier := by
  let e := C.homeomorph.symm
  let f := Subtype.val ∘ e
  have hImage : f '' univ = C.carrier := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, mem_univ _, congrArg Subtype.val hy⟩
  rw [← hImage]
  exact isPreconnected_univ.image f (continuous_subtype_val.comp e.continuous).continuousOn

private theorem subsingleton_of_isPreconnected_of_isDiscrete {n : ℕ} {A : Set (Rn n)}
    (hc : IsPreconnected A) (hd : IsDiscrete A) : A.Subsingleton := by
  letI : DiscreteTopology A := isDiscrete_iff_discreteTopology.mp hd
  letI : PreconnectedSpace A := Subtype.preconnectedSpace hc
  intro x hx y hy
  have h := (isPreconnected_univ : IsPreconnected (univ : Set A)).subsingleton
    (mem_univ (⟨x, hx⟩ : A)) (mem_univ (⟨y, hy⟩ : A))
  exact congrArg Subtype.val h

namespace OMinStructure

/-- A definable map that is locally injective on its domain splits into
finitely many definable pieces on which the coordinate projection has a
continuous definable inverse. -/
theorem exists_continuous_sections_of_locally_injective (S : OMinStructure) {d n : ℕ}
    {X : Set (Rn n)} {π : Rn n → Rn d} (hX : S.Definable X) (hπ : S.DefinableMap X π)
    (hLocal : ∀ x ∈ X, ∃ r > 0, InjOn π (X ∩ Metric.ball x r)) :
    ∃ (N : ℕ) (C : Fin N → Set (Rn n)) (s : Fin N → Rn d → Rn n),
      (∀ i, C i ⊆ X ∧ S.Definable (C i) ∧ S.DefinableMap (π '' C i) (s i) ∧
        ContinuousOn (s i) (π '' C i) ∧ LeftInvOn (s i) π (C i)) ∧ X ⊆ ⋃ i, C i := by
  classical
  let G := (fun x => Fin.append (π x) x) '' X
  have hId : S.DefinableMap X id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hX
  have hG : S.Definable G := S.definable_image (definableMap_append hπ hId)
  have hMem (a : Rn d) (x : Rn n) : Fin.append a x ∈ G ↔ x ∈ X ∧ π x = a := by
    constructor
    · rintro ⟨y, hy, he⟩
      have hY := congrArg (splitAtEquiv d n) he
      simp only [splitAtEquiv_fin_append, Prod.mk.injEq] at hY
      exact ⟨hY.2 ▸ hy, hY.2 ▸ hY.1⟩
    · rintro ⟨hx, hEq⟩
      exact ⟨x, hx, congrArg (fun z => Fin.append z x) hEq⟩
  obtain ⟨D, hAdapt, hCells, _⟩ :=
    S.hasSharedPrefixCellDecomposition (d + n) [G] (by simpa using hG)
  let cells := D.cells.filter (fun c => decide (c.carrier ⊆ G))
  let E (i : Fin cells.length) := cells[i]
  have hE (i : Fin cells.length) : E i ∈ D.cells ∧ (E i).carrier ⊆ G := by
    have h := List.mem_filter.mp (List.getElem_mem (l := cells) (n := i.val) i.isLt)
    exact ⟨h.1, of_decide_eq_true h.2⟩
  have hFiber (i : Fin cells.length) (a : Rn d) :
      (coordinateFiber a (E i).carrier).Subsingleton := by
    let F := coordinateFiber a (E i).carrier
    rcases F.eq_empty_or_nonempty with hEmpty | hNe
    · rw [show coordinateFiber a (E i).carrier = ∅ from hEmpty]
      exact Set.subsingleton_empty
    have hF (y : Rn n) (hy : y ∈ F) : y ∈ X ∧ π y = a := (hMem a y).mp ((hE i).2 hy)
    obtain ⟨B, hB, _⟩ := (hCells (E i) (hE i).1).exists_coordinateFiberCell a hNe
    have hConn : IsPreconnected F := by
      change IsPreconnected (coordinateFiber a (E i).carrier)
      rw [← hB]
      exact cell_isPreconnected B
    have hDisc : IsDiscrete F := by
      apply isDiscrete_iff_forall_exists_isOpen.mpr
      intro y hy
      obtain ⟨r, hr, hInj⟩ := hLocal y (hF y hy).1
      refine ⟨Metric.ball y r, Metric.isOpen_ball, ?_⟩
      ext z
      constructor
      · rintro ⟨hz, hzF⟩
        exact mem_singleton_iff.mpr (hInj ⟨(hF z hzF).1, hz⟩ ⟨(hF y hy).1, Metric.mem_ball_self hr⟩
          ((hF z hzF).2.trans (hF y hy).2.symm))
      · rintro hz
        rw [mem_singleton_iff.mp hz]
        exact ⟨Metric.mem_ball_self hr, hy⟩
    exact subsingleton_of_isPreconnected_of_isDiscrete hConn hDisc
  choose P hP hCont using fun i : Fin cells.length => (hCells (E i) (hE i).1).exists_continuous_splitCellOf
  let C (i : Fin cells.length) := (fun z => (splitAtEquiv d n z).2) '' (E i).carrier
  have hCover (i : Fin cells.length) {x : Rn n} (hx : x ∈ C i) :
      Fin.append (π x) x ∈ (E i).carrier := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨⟨a, y⟩, rfl⟩ := (splitAtEquiv d n).symm.surjective z
    rw [splitAtEquiv_symm_apply] at hz
    change Fin.append (π (((splitAtEquiv d n) ((splitAtEquiv d n).symm (a, y))).2))
      (((splitAtEquiv d n) ((splitAtEquiv d n).symm (a, y))).2) ∈ (E i).carrier
    rw [Equiv.apply_symm_apply]
    have h := (hMem a y).mp ((hE i).2 hz)
    rwa [h.2]
  have hDef (i : Fin cells.length) : S.Definable (C i) :=
    S.definable_image (S.definableMap_coordinateEmbedding (Fin.natAddEmb d) (E i).definable)
  refine ⟨cells.length, C, fun i => (P i).selector, ?_, ?_⟩
  · intro i
    have hSub : C i ⊆ X := fun x hx => ((hMem (π x) x).mp ((hE i).2 (hCover i hx))).1
    have hImage : S.Definable (π '' C i) := S.definable_image (S.definable_restrict hSub (hDef i) hπ)
    have hDomain : π '' C i ⊆ (P i).domain := by
      rintro _ ⟨x, hx, rfl⟩
      apply ((P i).domain_eq_projection (π x)).mpr
      exact ⟨x, (hP i).symm ▸ hCover i hx⟩
    refine ⟨hSub, hDef i, S.definable_restrict hDomain hImage (P i).selector_definable,
      (hCont i).mono hDomain, ?_⟩
    intro x hx
    have hπx : π x ∈ (P i).domain := hDomain (mem_image_of_mem π hx)
    apply hFiber i (π x)
    · exact (hP i) ▸ (P i).selector_mem hπx
    · exact hCover i hx
  · intro x hx
    obtain ⟨c, hc, hMemC⟩ := D.cover (Fin.append (π x) x)
    have hGx := (hMem (π x) x).mpr ⟨hx, rfl⟩
    obtain hSub | hDisj := hAdapt G (by simp) c hc
    · have hList : c ∈ cells := List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩
      obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hList
      refine mem_iUnion.mpr ⟨⟨i, hi⟩, Fin.append (π x) x, ?_, ?_⟩
      · change Fin.append (π x) x ∈ cells[i].carrier
        rwa [hGet]
      · simp only [splitAtEquiv_fin_append]
    · exact (Set.disjoint_left.mp hDisj hMemC hGx).elim

end OMinStructure

end LeanOMIN
