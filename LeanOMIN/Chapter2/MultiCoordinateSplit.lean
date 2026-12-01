import LeanOMIN.Chapter2.BandSelectors
import LeanOMIN.Chapter2.PiecewiseContinuityStep

open Set Function

namespace LeanOMIN

/-- Appending the coordinate blocks of two definable maps gives a definable map. -/
theorem definableMap_append {S : OMinStructure} {m n d : ℕ}
    {A : Set (Rn d)} {f : Rn d → Rn m} {g : Rn d → Rn n}
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => Fin.append (f x) (g x)) := by
  have h := S.definableMap_prodMk hf hg
  change S.Definable (encodeSet (Rn d × (Rn m × Rn n)) (rawGraph A (fun x => (f x, g x)))) at h
  change S.Definable (encodeSet (Rn d × Rn (m + n)) (rawGraph A (fun x => Fin.append (f x) (g x))))
  convert h using 1
  ext z
  let p := splitAtEquiv d (m + n) z
  change (p.1 ∈ A ∧ p.2 = Fin.append (f p.1) (g p.1)) ↔
    (p.1 ∈ A ∧ splitAtEquiv m n p.2 = (f p.1, g p.1))
  rw [← splitAtEquiv_symm_apply]
  exact and_congr_right fun _ => (splitAtEquiv m n).eq_symm_apply

private theorem append_assoc_one {m n : ℕ} (x : Rn m) (y : Rn n) (t : Rn 1) :
    Fin.append (Fin.append x y) t = Fin.append x (Fin.append y t) := by
  simpa using Fin.append_assoc x y t

namespace SplitCellOf

/-- A cell already in the base space has a selector into the zero-dimensional fiber. -/
def ofCell {S : OMinStructure} {m : ℕ} (c : CellOf S.Definable m) :
    SplitCellOf S.Definable m 0 where
  core := c
  domain := c.carrier
  domain_definable := c.definable
  selector := fun _ => Fin.elim0
  selector_definable := S.definable_const _ _ c.definable
  selector_mem := fun {_} hx => by simpa using hx
  domain_eq_projection x := by
    constructor
    · intro hx
      exact ⟨Fin.elim0, by simpa using hx⟩
    · rintro ⟨y, hy⟩
      have he : y = Fin.elim0 := funext fun i => i.elim0
      simpa [he] using hy

/-- Extend a split selector by choosing one more coordinate over its selected point. -/
def extend {S : OMinStructure} {m n : ℕ} (c : SplitCellOf S.Definable m n)
    (d : SplitCellOf S.Definable (m + n) 1) (hdomain : d.domain = c.core.carrier) :
    SplitCellOf S.Definable m (n + 1) where
  core := d.core
  domain := c.domain
  domain_definable := c.domain_definable
  selector := fun x => Fin.append (c.selector x) (d.selector (Fin.append x (c.selector x)))
  selector_definable := by
    have hid : S.DefinableMap c.domain (fun x : Rn m => x) :=
      S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) c.domain_definable
    have happ := definableMap_append hid c.selector_definable
    have hcomp := S.definable_comp happ d.selector_definable
      (fun x hx => hdomain.symm ▸ c.selector_mem (x := x) hx)
    exact definableMap_append c.selector_definable hcomp
  selector_mem := by
    intro x hx
    rw [← append_assoc_one]
    apply d.selector_mem
    rw [hdomain]
    exact c.selector_mem hx
  domain_eq_projection x := by
    constructor
    · intro hx
      have hbase : Fin.append x (c.selector x) ∈ d.domain :=
        hdomain.symm ▸ c.selector_mem hx
      exact ⟨_, append_assoc_one x (c.selector x) _ ▸ d.selector_mem hbase⟩
    · rintro ⟨y, hy⟩
      obtain ⟨⟨u, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective y
      rw [splitAtEquiv_symm_apply, ← append_assoc_one] at hy
      have hbase := (d.domain_eq_projection (Fin.append x u)).mpr ⟨t, hy⟩
      exact (c.domain_eq_projection x).mpr ⟨u, hdomain ▸ hbase⟩

end SplitCellOf

/-- Each recursive cylindrical cell has a definable selector for any trailing block. -/
theorem IsCylindricalCell.exists_splitCellOf {S : OMinStructure} [DefinableRealField S]
    {m n : ℕ} {c : CellOf S.Definable (m + n)} (hc : IsCylindricalCell S c) :
    ∃ C : SplitCellOf S.Definable m n, C.core = c := by
  induction n with
  | zero => exact ⟨SplitCellOf.ofCell c, rfl⟩
  | succ n ih =>
    cases hc with
    | @graph _ base hbase f hf hcont =>
      obtain ⟨C, hC⟩ := ih hbase
      exact ⟨C.extend (SplitCellOf.graph base hf hcont) (congrArg CellOf.carrier hC.symm), rfl⟩
    | @boundedBand _ base hbase f g hf hg hfcont hgcont hlt =>
      obtain ⟨C, hC⟩ := ih hbase
      exact ⟨C.extend (SplitCellOf.boundedBand base hf hg hfcont hgcont hlt)
        (congrArg CellOf.carrier hC.symm), rfl⟩
    | @halfInfiniteBand _ base hbase f hf hcont =>
      obtain ⟨C, hC⟩ := ih hbase
      exact ⟨C.extend (SplitCellOf.halfInfiniteBand base hf hcont)
        (congrArg CellOf.carrier hC.symm), rfl⟩
    | @belowBand _ base hbase g hg hcont =>
      obtain ⟨C, hC⟩ := ih hbase
      exact ⟨C.extend (SplitCellOf.belowBand base hg hcont) (congrArg CellOf.carrier hC.symm), rfl⟩
    | @fullBand _ base hbase =>
      obtain ⟨C, hC⟩ := ih hbase
      exact ⟨C.extend (SplitCellOf.fullBand base) (congrArg CellOf.carrier hC.symm), rfl⟩

/-- Equip a recursive decomposition with selectors while preserving the ordered list of cells. -/
theorem CdcdOf.exists_splitCdcdOf {S : OMinStructure} [DefinableRealField S]
    {m n : ℕ} (D : CdcdOf S.Definable (m + n))
    (hCells : ∀ c ∈ D.cells, IsCylindricalCell S c) :
    ∃ E : SplitCdcdOf S.Definable m n, E.toCdcd = D := by
  classical
  let lift (c : CellOf S.Definable (m + n)) (hc : IsCylindricalCell S c) :=
    Classical.choose (hc.exists_splitCellOf (m := m) (n := n))
  have hlift c hc : (lift c hc).core = c := Classical.choose_spec (hc.exists_splitCellOf (m := m) (n := n))
  let E : SplitCdcdOf S.Definable m n :=
    { cells := D.cells.pmap lift hCells
      cover := by
        intro x
        obtain ⟨c, hc, hx⟩ := D.cover x
        refine ⟨lift c (hCells c hc), List.mem_pmap_of_mem hc, ?_⟩
        rwa [hlift c (hCells c hc)]
      disjoint := D.disjoint.pmap hCells (by
        intro c hc d hd hcd
        rwa [hlift c hc, hlift d hd]) }
  have he : E.toCdcd.cells = D.cells := by
    change (D.cells.pmap lift hCells).map SplitCellOf.core = D.cells
    rw [List.map_pmap]
    calc
      _ = D.cells.pmap (fun c _ => c) hCells :=
        List.pmap_congr_left _ (fun c _ hc _ => hlift c hc)
      _ = D.cells := by simp
  have hExt (P Q : CdcdOf S.Definable (m + n)) (h : P.cells = Q.cells) : P = Q := by
    cases P
    cases Q
    cases h
    rfl
  exact ⟨E, hExt _ _ he⟩

/-- Recursive cell decomposition gives adapted split decompositions for any coordinate split. -/
theorem OMinStructure.splitCellDecomposition_of_recursive (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} (hCD : S.HasRecursiveCellDecomposition (m + n))
    (sets : List (Set (Rn (m + n)))) (hsets : ∀ A ∈ sets, S.Definable A) :
    ∃ E : SplitCdcdOf S.Definable m n, E.AdaptedTo sets ∧
      ∀ c ∈ E.cells, IsCylindricalCell S c.core := by
  obtain ⟨D, hadapt, hCells⟩ := hCD sets hsets
  obtain ⟨E, hE⟩ := D.exists_splitCdcdOf hCells
  refine ⟨E, ?_, ?_⟩
  · change E.toCdcd.AdaptedTo sets
    rwa [hE]
  · intro c hc
    apply hCells
    rw [← hE]
    exact List.mem_map_of_mem hc

end LeanOMIN
