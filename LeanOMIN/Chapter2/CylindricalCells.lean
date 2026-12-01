import LeanOMIN.Chapter2.BandHomeomorph
import LeanOMIN.Chapter2.GraphCell

open Set

namespace LeanOMIN

/-- A continuous open map pulls back a set with nowhere dense closure to one with the same property. -/
theorem interior_closure_preimage_eq_empty_of_continuous_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hopen : IsOpenMap f) {A : Set Y}
    (hA : interior (closure A) = ∅) : interior (closure (f ⁻¹' A)) = ∅ := by
  rw [← hopen.preimage_closure_eq_closure_preimage hf,
    ← hopen.preimage_interior_eq_interior_preimage hf, hA, preimage_empty]

private theorem interior_closure_eq_empty_of_prefixProjection {m : ℕ}
    {B : Set (Rn (m + 1))} {A : Set (Rn m)}
    (hproj : prefixProjection m 1 B ⊆ A) (hA : interior (closure A) = ∅) :
    interior (closure B) = ∅ := by
  let e := (Fin.appendHomeomorph (X := ℝ) m 1).symm
  let p : Rn (m + 1) → Rn m := Prod.fst ∘ e
  have he (z : Rn (m + 1)) : e z = splitAtEquiv m 1 z := by
    apply e.symm.injective
    rw [Homeomorph.symm_apply_apply]
    change z = Fin.append (splitAtEquiv m 1 z).1 (splitAtEquiv m 1 z).2
    rw [← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
  have hsub : B ⊆ p ⁻¹' A := by
    intro z hz
    change (e z).1 ∈ A
    rw [he]
    refine hproj ⟨(splitAtEquiv m 1 z).2, ?_⟩
    rw [← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
    exact hz
  have hpre : interior (closure (p ⁻¹' A)) = ∅ :=
    interior_closure_preimage_eq_empty_of_continuous_open
      (continuous_fst.comp e.continuous) (isOpenMap_fst.comp e.isOpenMap) hA
  exact eq_empty_of_subset_empty (hpre ▸ interior_mono (closure_mono hsub))

namespace CellOf

/-- The unique cell of dimension zero. -/
def zero (S : OMinStructure) : CellOf S.Definable 0 where
  carrier := univ
  definable := S.definable_univ
  shape := .zero
  homeomorph := Homeomorph.Set.univ (Rn 0)

/-- The chart of a zero-dimensional cell identifies every pair of its points. -/
theorem subsingleton_of_dimension_zero {Def : ∀ {n : ℕ}, Set (Rn n) → Prop} {m : ℕ}
    (c : CellOf Def m) (hdim : c.shape.dim = 0) : c.carrier.Subsingleton := by
  intro x hx y hy
  have heq : (⟨x, hx⟩ : c.carrier) = ⟨y, hy⟩ := c.homeomorph.injective <| by
    funext i
    exact Fin.elim0 (Fin.cast hdim i)
  exact congrArg Subtype.val heq

end CellOf

/-- A cell obtained from the dimension-zero cell by taking graphs and bands. -/
inductive IsCylindricalCell (S : OMinStructure) : {n : ℕ} → CellOf S.Definable n → Prop
  | zero : IsCylindricalCell S (CellOf.zero S)
  | graph {m : ℕ} {base : CellOf S.Definable m} (hbase : IsCylindricalCell S base)
      {f : Rn m → Rn 1} (hf : S.DefinableMap base.carrier f)
      (hcont : ContinuousOn f base.carrier) : IsCylindricalCell S (base.graph hf hcont)
  | boundedBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsCylindricalCell S base)
      {f g : Rn m → ℝ} (hf : S.DefinableScalarMap base.carrier f)
      (hg : S.DefinableScalarMap base.carrier g) (hfcont : ContinuousOn f base.carrier)
      (hgcont : ContinuousOn g base.carrier) (hlt : ∀ x ∈ base.carrier, f x < g x) :
      IsCylindricalCell S (base.boundedBand hf hg hfcont hgcont hlt)
  | halfInfiniteBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsCylindricalCell S base)
      {f : Rn m → ℝ} (hf : S.DefinableScalarMap base.carrier f)
      (hcont : ContinuousOn f base.carrier) :
      IsCylindricalCell S (base.halfInfiniteBand hf hcont)
  | belowBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsCylindricalCell S base)
      {g : Rn m → ℝ} (hg : S.DefinableScalarMap base.carrier g)
      (hcont : ContinuousOn g base.carrier) :
      IsCylindricalCell S (base.belowBand hg hcont)
  | fullBand {m : ℕ} {base : CellOf S.Definable m} (hbase : IsCylindricalCell S base) :
      IsCylindricalCell S base.fullBand

private theorem band_dimension_dichotomy {m d : ℕ} {A : Set (Rn m)}
    {B : Set (Rn (m + 1))} (hproj : prefixProjection m 1 B = A)
    (hopen : IsOpen A → IsOpen B)
    (ih : (d = m ∧ IsOpen A) ∨ (d < m ∧ interior (closure A) = ∅)) :
    (d + 1 = m + 1 ∧ IsOpen B) ∨ (d + 1 < m + 1 ∧ interior (closure B) = ∅) := by
  rcases ih with ⟨rfl, hA⟩ | ⟨hd, hA⟩
  · exact Or.inl ⟨rfl, hopen hA⟩
  · exact Or.inr ⟨Nat.succ_lt_succ hd,
      interior_closure_eq_empty_of_prefixProjection hproj.le hA⟩

/-- A recursive cell either fills its ambient dimension and is open, or has smaller dimension and
nowhere dense closure. -/
theorem IsCylindricalCell.dimension_dichotomy {S : OMinStructure} {n : ℕ}
    {c : CellOf S.Definable n} (hc : IsCylindricalCell S c) :
    (c.shape.dim = n ∧ IsOpen c.carrier) ∨
      (c.shape.dim < n ∧ interior (closure c.carrier) = ∅) := by
  induction hc with
  | zero =>
      exact Or.inl ⟨rfl, isOpen_univ⟩
  | graph _ _ hcont ih =>
      have hdim := ih.elim (fun h => h.1.le) (fun h => h.1.le)
      exact Or.inr ⟨Nat.lt_succ_of_le hdim, interior_closure_graphCell hcont⟩
  | boundedBand _ _ _ hfcont hgcont hlt ih =>
      exact band_dimension_dichotomy (prefixProjection_boundedBand_of_lt hlt)
        (isOpen_boundedBand_iff hfcont hgcont hlt).mpr ih
  | halfInfiniteBand _ _ hcont ih =>
      exact band_dimension_dichotomy (prefixProjection_halfInfiniteBand _ _)
        (isOpen_halfInfiniteBand_iff hcont).mpr ih
  | belowBand _ _ hcont ih =>
      exact band_dimension_dichotomy (prefixProjection_belowBand _ _)
        (isOpen_belowBand_iff hcont).mpr ih
  | fullBand _ ih =>
      exact band_dimension_dichotomy (prefixProjection_fullBand _)
        isOpen_fullBand_iff.mpr ih

theorem IsCylindricalCell.isOpen_iff_dimension_eq {S : OMinStructure} {n : ℕ}
    {c : CellOf S.Definable n} (hc : IsCylindricalCell S c) :
    IsOpen c.carrier ↔ c.shape.dim = n := by
  rcases hc.dimension_dichotomy with ⟨hdim, hopen⟩ | ⟨hdim, hempty⟩
  · exact ⟨fun _ => hdim, fun _ => hopen⟩
  · constructor
    · intro hopen
      obtain ⟨x, hx⟩ := c.isConnected.1
      have h : c.carrier ⊆ interior (closure c.carrier) :=
        interior_maximal subset_closure hopen
      have hx' := h hx
      rw [hempty] at hx'
      exact hx'.elim
    · exact fun he => False.elim (hdim.ne he)

private def lowerCellUnion {S : OMinStructure} {n : ℕ} (L : List (CellOf S.Definable n)) :
    Set (Rn n) :=
  {x | ∃ c ∈ L, c.shape.dim < n ∧ x ∈ c.carrier}

private theorem interior_closure_lowerCellUnion {S : OMinStructure} {n : ℕ}
    (L : List (CellOf S.Definable n)) (hL : ∀ c ∈ L, IsCylindricalCell S c) :
    interior (closure (lowerCellUnion L)) = ∅ := by
  induction L with
  | nil => simp [lowerCellUnion]
  | cons c cs ih =>
    have htail := ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    have he : lowerCellUnion (c :: cs) =
        {x | c.shape.dim < n ∧ x ∈ c.carrier} ∪ lowerCellUnion cs := by
      ext x
      simp [lowerCellUnion]
    rw [he, closure_union, interior_union_isClosed_of_interior_empty isClosed_closure htail]
    by_cases hdim : c.shape.dim < n
    · have h := (hL c List.mem_cons_self).dimension_dichotomy
      exact h.elim (fun h => False.elim (hdim.ne h.1)) (fun h => by simpa [hdim] using h.2)
    · simp [hdim]

/-- In a finite cylindrical decomposition, the union of the full-dimensional cells is dense. -/
theorem CdcdOf.dense_fullDimension {S : OMinStructure} {n : ℕ} (D : CdcdOf S.Definable n)
    (hD : ∀ c ∈ D.cells, IsCylindricalCell S c) :
    Dense {x | ∃ c ∈ D.cells, c.shape.dim = n ∧ x ∈ c.carrier} := by
  rw [dense_iff_inter_open]
  intro U hopen hU
  by_contra hn
  have hsub : U ⊆ lowerCellUnion D.cells := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := D.cover x
    rcases (hD c hc).dimension_dichotomy with ⟨hdim, -⟩ | ⟨hdim, -⟩
    · exact False.elim (hn ⟨x, hx, c, hc, hdim, hxc⟩)
    · exact ⟨c, hc, hdim, hxc⟩
  obtain ⟨x, hx⟩ := hU
  have h := interior_maximal (hsub.trans subset_closure) hopen hx
  rw [interior_closure_lowerCellUnion D.cells hD] at h
  exact h

end LeanOMIN
