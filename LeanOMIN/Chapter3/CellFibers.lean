import LeanOMIN.Chapter2.MultiCoordinateSplit
import LeanOMIN.Chapter3.ConnectedComponents

open Set

namespace LeanOMIN

/-- The fiber of a set over a fixed initial block of coordinates. -/
def coordinateFiber {m n : ℕ} (a : Rn m) (A : Set (Rn (m + n))) : Set (Rn n) :=
  {y | Fin.append a y ∈ A}

/-- Fixing the initial coordinates of a definable set gives a definable fiber. -/
theorem OMinStructure.definableCoordinateFiber (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) (a : Rn m) :
    S.Definable (coordinateFiber a A) := by
  have hid : S.DefinableMap (univ : Set (Rn n)) (fun y => y) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) S.definable_univ
  have hAppend := definableMap_append (S.definable_const (univ : Set (Rn n)) a S.definable_univ) hid
  simpa only [coordinateFiber, mem_univ, true_and] using S.definable_preimageOn hAppend hA

private theorem append_assoc_one {m n : ℕ} (a : Rn m) (y : Rn n) (t : Rn 1) :
    Fin.append (Fin.append a y) t = Fin.append a (Fin.append y t) := by
  simpa using Fin.append_assoc a y t

private theorem definableMap_fixPrefix {S : OMinStructure} {m n k : ℕ} (a : Rn m)
    {A : Set (Rn (m + n))} {B : Set (Rn n)} {f : Rn (m + n) → Rn k}
    (hB : S.Definable B) (hBA : B ⊆ coordinateFiber a A) (hf : S.DefinableMap A f) :
    S.DefinableMap B (fun y => f (Fin.append a y)) := by
  have hid : S.DefinableMap B (fun y => y) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) hB
  exact S.definable_comp (definableMap_append (S.definable_const B a hB) hid) hf (fun _ hy => hBA hy)

private theorem continuousOn_fixPrefix {m n : ℕ} (a : Rn m) {Y : Type*} [TopologicalSpace Y]
    {A : Set (Rn (m + n))} {B : Set (Rn n)} {f : Rn (m + n) → Y}
    (hBA : B ⊆ coordinateFiber a A) (hf : ContinuousOn f A) :
    ContinuousOn (fun y => f (Fin.append a y)) B :=
  hf.comp ((Fin.appendHomeomorph m n).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn (fun _ hy => hBA hy)

private theorem coordinateFiber_nonempty_of_succ {m n : ℕ} (a : Rn m)
    {A : Set (Rn (m + (n + 1)))} {B : Set (Rn (m + n))}
    (hAB : prefixProjection (m + n) 1 A ⊆ B) (ha : (coordinateFiber a A).Nonempty) :
    (coordinateFiber a B).Nonempty := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
  refine ⟨y, hAB ⟨t, ?_⟩⟩
  rw [append_assoc_one]
  change Fin.append a ((splitAtEquiv n 1).symm (y, t)) ∈ A at hz
  rw [splitAtEquiv_symm_apply] at hz
  exact hz

private theorem eq_coordinateFiber_succ {m n : ℕ} (a : Rn m)
    {A : Set (Rn (m + (n + 1)))} {B : Set (Rn (n + 1))}
    (h : ∀ y : Rn n, ∀ t : Rn 1, Fin.append y t ∈ B ↔ Fin.append (Fin.append a y) t ∈ A) :
    B = coordinateFiber a A := by
  ext z
  obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
  rw [splitAtEquiv_symm_apply]
  change Fin.append y t ∈ B ↔ Fin.append a (Fin.append y t) ∈ A
  rw [← append_assoc_one]
  exact h y t

private theorem prefixCell_eq_projection_step {S : OMinStructure} {m n : ℕ}
    {P : CellOf S.Definable m} {A : Set (Rn (m + n + 1))} {B : Set (Rn (m + n))}
    (hP : P.carrier = prefixProjection m n B) (hAB : prefixProjection (m + n) 1 A = B) :
    P.carrier = prefixProjection m (n + 1) A := by
  rw [hP, ← hAB, prefixProjection_step]

/-- A nonempty fiber of a recursive cylindrical cell is a recursive cylindrical
cell. Its dimension and the dimension of the prefix cell add to the original dimension. -/
theorem IsCylindricalCell.exists_coordinateFiberCell_with_dimension {S : OMinStructure} {m n : ℕ}
    {C : CellOf S.Definable (m + n)} (hC : IsCylindricalCell S C) (a : Rn m)
    (ha : (coordinateFiber a C.carrier).Nonempty) :
    ∃ B : CellOf S.Definable n, B.carrier = coordinateFiber a C.carrier ∧ IsCylindricalCell S B ∧
      ∃ P : CellOf S.Definable m, P.carrier = prefixProjection m n C.carrier ∧
        IsCylindricalCell S P ∧ P.shape.dim + B.shape.dim = C.shape.dim := by
  induction n with
  | zero =>
    refine ⟨CellOf.zero S, ?_, .zero, C, (prefixProjection_zero C.carrier).symm, hC, rfl⟩
    ext y
    obtain ⟨z, hz⟩ := ha
    have h : y = z := funext fun i => i.elim0
    exact ⟨fun _ => h ▸ hz, fun _ => mem_univ y⟩
  | succ n ih =>
    cases hC with
    | @graph _ D hD f hf hcont =>
      have hproj := prefixProjection_graphCell D.carrier f
      obtain ⟨B, he, hB, P, hP, hPcell, hdim⟩ := ih hD (coordinateFiber_nonempty_of_succ a hproj.le ha)
      have hsub := he.le
      let E := B.graph (definableMap_fixPrefix a B.definable hsub hf) (continuousOn_fixPrefix a hsub hcont)
      refine ⟨E, eq_coordinateFiber_succ a (fun y t => ?_), .graph hB _ _,
        P, prefixCell_eq_projection_step hP hproj, hPcell, hdim⟩
      change Fin.append y t ∈ graphCell B.carrier (fun y => f (Fin.append a y)) ↔
        Fin.append (Fin.append a y) t ∈ graphCell D.carrier f
      simp [he, coordinateFiber]
    | @boundedBand _ D hD f g hf hg hfc hgc hlt =>
      have hproj := prefixProjection_boundedBand_of_lt hlt
      obtain ⟨B, he, hB, P, hPcellCarrier, hPcell, hdim⟩ :=
        ih hD (coordinateFiber_nonempty_of_succ a hproj.le ha)
      have hsub := he.le
      have hf' := definableMap_fixPrefix a B.definable hsub (S.definableMap_scalarToRn1_iff.mpr hf)
      have hg' := definableMap_fixPrefix a B.definable hsub (S.definableMap_scalarToRn1_iff.mpr hg)
      have hlt' := fun y hy => hlt (Fin.append a y) (hsub hy)
      let E := B.boundedBand (S.definableMap_scalarToRn1_iff.mp hf') (S.definableMap_scalarToRn1_iff.mp hg')
        (continuousOn_fixPrefix a hsub hfc) (continuousOn_fixPrefix a hsub hgc) hlt'
      refine ⟨E, eq_coordinateFiber_succ a (fun y t => ?_), .boundedBand hB _ _ _ _ _,
        P, prefixCell_eq_projection_step hPcellCarrier hproj, hPcell, ?_⟩
      · rw [← scalarToRn1_rn1ToScalar t]
        change Fin.append y (scalarToRn1 (rn1ToScalar t)) ∈
          LeanOMIN.boundedBand B.carrier (fun y => f (Fin.append a y)) (fun y => g (Fin.append a y)) ↔
          Fin.append (Fin.append a y) (scalarToRn1 (rn1ToScalar t)) ∈ LeanOMIN.boundedBand D.carrier f g
        simp only [fin_append_mem_boundedBand, he, coordinateFiber, mem_setOf_eq]
      · exact congrArg Nat.succ hdim
    | @halfInfiniteBand _ D hD f hf hcont =>
      have hproj := prefixProjection_halfInfiniteBand D.carrier f
      obtain ⟨B, he, hB, P, hP, hPcell, hdim⟩ := ih hD (coordinateFiber_nonempty_of_succ a hproj.le ha)
      have hsub := he.le
      have hf' := definableMap_fixPrefix a B.definable hsub (S.definableMap_scalarToRn1_iff.mpr hf)
      let E := B.halfInfiniteBand (S.definableMap_scalarToRn1_iff.mp hf') (continuousOn_fixPrefix a hsub hcont)
      refine ⟨E, eq_coordinateFiber_succ a (fun y t => ?_), .halfInfiniteBand hB _ _,
        P, prefixCell_eq_projection_step hP hproj, hPcell, congrArg Nat.succ hdim⟩
      rw [← scalarToRn1_rn1ToScalar t]
      change Fin.append y (scalarToRn1 (rn1ToScalar t)) ∈
        LeanOMIN.halfInfiniteBand B.carrier (fun y => f (Fin.append a y)) ↔
        Fin.append (Fin.append a y) (scalarToRn1 (rn1ToScalar t)) ∈ LeanOMIN.halfInfiniteBand D.carrier f
      simp only [fin_append_mem_halfInfiniteBand, he, coordinateFiber, mem_setOf_eq]
    | @belowBand _ D hD g hg hcont =>
      have hproj := prefixProjection_belowBand D.carrier g
      obtain ⟨B, he, hB, P, hP, hPcell, hdim⟩ := ih hD (coordinateFiber_nonempty_of_succ a hproj.le ha)
      have hsub := he.le
      have hg' := definableMap_fixPrefix a B.definable hsub (S.definableMap_scalarToRn1_iff.mpr hg)
      let E := B.belowBand (S.definableMap_scalarToRn1_iff.mp hg') (continuousOn_fixPrefix a hsub hcont)
      refine ⟨E, eq_coordinateFiber_succ a (fun y t => ?_), .belowBand hB _ _,
        P, prefixCell_eq_projection_step hP hproj, hPcell, congrArg Nat.succ hdim⟩
      rw [← scalarToRn1_rn1ToScalar t]
      change Fin.append y (scalarToRn1 (rn1ToScalar t)) ∈
        LeanOMIN.belowBand B.carrier (fun y => g (Fin.append a y)) ↔
        Fin.append (Fin.append a y) (scalarToRn1 (rn1ToScalar t)) ∈ LeanOMIN.belowBand D.carrier g
      simp only [fin_append_mem_belowBand, he, coordinateFiber, mem_setOf_eq]
    | @fullBand _ D hD =>
      have hproj := prefixProjection_fullBand D.carrier
      obtain ⟨B, he, hB, P, hP, hPcell, hdim⟩ := ih hD (coordinateFiber_nonempty_of_succ a hproj.le ha)
      refine ⟨B.fullBand, eq_coordinateFiber_succ a (fun y t => ?_), .fullBand hB,
        P, prefixCell_eq_projection_step hP hproj, hPcell, congrArg Nat.succ hdim⟩
      change Fin.append y t ∈ LeanOMIN.fullBand B.carrier ↔
        Fin.append (Fin.append a y) t ∈ LeanOMIN.fullBand D.carrier
      simp [he, coordinateFiber]

/-- A nonempty coordinate fiber inherits the recursive cylindrical cell shape. -/
theorem IsCylindricalCell.exists_coordinateFiberCell {S : OMinStructure} {m n : ℕ}
    {C : CellOf S.Definable (m + n)} (hC : IsCylindricalCell S C) (a : Rn m)
    (ha : (coordinateFiber a C.carrier).Nonempty) :
    ∃ B : CellOf S.Definable n, B.carrier = coordinateFiber a C.carrier ∧ IsCylindricalCell S B := by
  obtain ⟨B, hCarrier, hB, _⟩ := hC.exists_coordinateFiberCell_with_dimension a ha
  exact ⟨B, hCarrier, hB⟩

/-- Restricting an adapted decomposition to a fiber gives an adapted decomposition
of the fiber space, with at most as many cells. -/
theorem CdcdOf.exists_coordinateFiberCdcd {S : OMinStructure} {m n : ℕ}
    (D : CdcdOf S.Definable (m + n)) (hCells : ∀ c ∈ D.cells, IsCylindricalCell S c)
    {sets : List (Set (Rn (m + n)))} (hAdapt : D.AdaptedTo sets) (a : Rn m) :
    ∃ E : CdcdOf S.Definable n, E.AdaptedTo (sets.map (coordinateFiber a)) ∧
      (∀ c ∈ E.cells, IsCylindricalCell S c) ∧ E.cells.length ≤ D.cells.length := by
  classical
  let hasFiber (c : CellOf S.Definable (m + n)) := decide (coordinateFiber a c.carrier).Nonempty
  let cells := D.cells.filter hasFiber
  have hTop (c : {c // c ∈ cells}) : c.val ∈ D.cells := (List.mem_filter.mp c.property).1
  have hFiber (c : {c // c ∈ cells}) : (coordinateFiber a c.val.carrier).Nonempty :=
    of_decide_eq_true (List.mem_filter.mp c.property).2
  choose slice hCarrier hSlice using fun c : {c // c ∈ cells} =>
    (hCells c.val (hTop c)).exists_coordinateFiberCell a (hFiber c)
  have hCover (y : Rn n) : ∃ c ∈ cells.attach.map slice, y ∈ c.carrier := by
    obtain ⟨C, hC, hy⟩ := D.cover (Fin.append a y)
    have hC' : C ∈ cells := List.mem_filter.mpr ⟨hC, decide_eq_true ⟨y, hy⟩⟩
    let c : {c // c ∈ cells} := ⟨C, hC'⟩
    exact ⟨slice c, List.mem_map.mpr ⟨c, List.mem_attach _ _, rfl⟩, (hCarrier c).symm ▸ hy⟩
  have hDisjoint : (cells.attach.map slice).Pairwise (fun c d => Disjoint c.carrier d.carrier) := by
    have hTopDisjoint : cells.attach.Pairwise (fun c d => Disjoint c.val.carrier d.val.carrier) := by
      rw [← List.pairwise_map, List.attach_map_val, List.pairwise_map]
      exact D.disjoint.filter hasFiber
    rw [List.pairwise_map]
    exact hTopDisjoint.imp (fun {c d} hcd => by
      rw [hCarrier c, hCarrier d]
      exact disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hcd hx hy))
  let E : CdcdOf S.Definable n := ⟨cells.attach.map slice, hCover, hDisjoint⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro A hA c hc
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
    rw [hCarrier C]
    rcases hAdapt B hB C.val (hTop C) with h | h
    · exact Or.inl (fun _ hy => h hy)
    · exact Or.inr (disjoint_left.mpr (fun _ hy hz => disjoint_left.mp h hy hz))
  · intro c hc
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
    exact hSlice C
  · simpa only [E, List.length_map, List.length_attach] using List.length_filter_le hasFiber D.cells

/-- Coste 3.12. A single finite bound works for the number of connected
components of every fiber in a definable family. -/
theorem OMinStructure.uniformBound_connectedComponents (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ k : ℕ, ∀ a : Rn m, let B := coordinateFiber a A
      let components := (fun x => connectedComponentIn B x) '' B
      components.Finite ∧ components.ncard ≤ k := by
  obtain ⟨D, hAdapt, hCells, _⟩ := S.hasSharedPrefixCellDecomposition (m + n) [A] (by simpa using hA)
  refine ⟨D.cells.length, fun a => ?_⟩
  obtain ⟨E, hE, _, hlen⟩ := D.exists_coordinateFiberCdcd hCells hAdapt a
  have hFiber : E.AdaptedTo [coordinateFiber a A] := hE
  exact ⟨E.finite_connectedComponents hFiber, (E.ncard_connectedComponents_le_length hFiber).trans hlen⟩

end LeanOMIN
