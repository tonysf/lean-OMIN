import LeanOMIN.Chapter3.DimensionValue
import LeanOMIN.Chapter3.LocallyClosed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Lower-dimensional definable sets have measure zero

Use the coordinate product measure to disintegrate a graph cell into
singleton fibers. A band above a null base lies in a null cylinder.
-/

open Set MeasureTheory

namespace LeanOMIN

private def prefixHeightEquiv (m : ℕ) : Rn (m + 1) ≃ᵐ Rn m × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).trans
    MeasurableEquiv.prodComm

private theorem measurePreserving_prefixHeightEquiv (m : ℕ) :
    MeasurePreserving (prefixHeightEquiv m) volume volume :=
  Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m))

private theorem prefixHeightEquiv_append {m : ℕ} (x : Rn m) (t : Rn 1) :
    prefixHeightEquiv m (Fin.append x t) = (x, t 0) := by
  apply Prod.ext
  · funext i
    change (Fin.append x t) ((Fin.last m).succAbove i) = x i
    rw [Fin.succAbove_last_apply]
    exact Fin.append_left x t i
  · change (Fin.append x t) (Fin.last m) = t 0
    exact Fin.append_right x t 0

private theorem prefixHeightEquiv_apply {m : ℕ} (z : Rn (m + 1)) :
    prefixHeightEquiv m z = ((splitAtEquiv m 1 z).1, (splitAtEquiv m 1 z).2 0) := by
  let p := splitAtEquiv m 1 z
  have hz : Fin.append p.1 p.2 = z := by
    rw [← splitAtEquiv_symm_apply]
    exact (splitAtEquiv m 1).symm_apply_apply z
  change prefixHeightEquiv m z = (p.1, p.2 0)
  rw [← hz, prefixHeightEquiv_append]

private theorem volume_prefixHeight_image {m : ℕ} (A : Set (Rn (m + 1))) :
    volume (prefixHeightEquiv m '' A) = volume A := by
  rw [← (measurePreserving_prefixHeightEquiv m).measure_preimage_equiv,
    (prefixHeightEquiv m).injective.preimage_image]

/-- Every cell carrier is Borel measurable. -/
theorem CellOf.measurableSet_carrier {Def : ∀ {n : ℕ}, Set (Rn n) → Prop} {n : ℕ}
    (c : CellOf Def n) : MeasurableSet c.carrier := by
  obtain ⟨U, Z, hU, hZ, he⟩ := c.isLocallyClosed
  rw [he]
  exact hU.measurableSet.inter hZ.measurableSet

private theorem volume_graphCell_eq_zero {m : ℕ} {A : Set (Rn m)} {f : Rn m → Rn 1}
    (hGraph : MeasurableSet (graphCell A f)) : volume (graphCell A f) = 0 := by
  rw [← volume_prefixHeight_image]
  let G := prefixHeightEquiv m '' graphCell A f
  have hG : MeasurableSet G := (prefixHeightEquiv m).measurableEmbedding.measurableSet_image' hGraph
  change ((volume : Measure (Rn m)).prod (volume : Measure ℝ)) G = 0
  rw [Measure.prod_apply hG]
  have hFiber (x : Rn m) : (volume : Measure ℝ) (Prod.mk x ⁻¹' G) = 0 := by
    apply measure_mono_null (t := {f x 0}) _ (measure_singleton _)
    rintro t ⟨z, hz, he⟩
    rw [prefixHeightEquiv_apply] at he
    obtain ⟨_, hValue⟩ := mem_graphCell.mp hz
    have hBase : (splitAtEquiv m 1 z).1 = x := congrArg Prod.fst he
    have hHeight : (splitAtEquiv m 1 z).2 0 = t := congrArg Prod.snd he
    exact mem_singleton_iff.mpr (hHeight.symm.trans (by rw [hValue, hBase]))
  simp_rw [hFiber, lintegral_zero]

private theorem volume_eq_zero_of_null_prefix {m : ℕ} {A : Set (Rn m)} {B : Set (Rn (m + 1))}
    (hproj : prefixProjection m 1 B ⊆ A) (hA : volume A = 0) : volume B = 0 := by
  rw [← volume_prefixHeight_image]
  have hSub : prefixHeightEquiv m '' B ⊆ A ×ˢ (univ : Set ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [prefixHeightEquiv_apply]
    refine ⟨hproj ⟨(splitAtEquiv m 1 z).2, ?_⟩, mem_univ _⟩
    rw [← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]
    exact hz
  apply measure_mono_null hSub
  change ((volume : Measure (Rn m)).prod (volume : Measure ℝ)) (A ×ˢ univ) = 0
  rw [Measure.prod_prod, hA, zero_mul]

/-- A cylindrical cell of strictly lower dimension than its ambient space
has Lebesgue measure zero. -/
theorem IsCylindricalCell.volume_eq_zero_of_shape_dim_lt {S : OMinStructure} {n : ℕ}
    {c : CellOf S.Definable n} (hc : IsCylindricalCell S c) :
    c.shape.dim < n → volume c.carrier = 0 := by
  induction hc with
  | zero =>
      exact fun h => (Nat.not_lt_zero _ h).elim
  | @graph m base _ f hf hcont _ =>
      intro _
      exact volume_graphCell_eq_zero (base.graph hf hcont).measurableSet_carrier
  | boundedBand _ _ _ _ _ hlt ih =>
      intro hd
      exact volume_eq_zero_of_null_prefix (prefixProjection_boundedBand_of_lt hlt).le
        (ih (Nat.lt_of_succ_lt_succ hd))
  | halfInfiniteBand _ _ _ ih =>
      intro hd
      exact volume_eq_zero_of_null_prefix (prefixProjection_halfInfiniteBand _ _).le
        (ih (Nat.lt_of_succ_lt_succ hd))
  | belowBand _ _ _ ih =>
      intro hd
      exact volume_eq_zero_of_null_prefix (prefixProjection_belowBand _ _).le
        (ih (Nat.lt_of_succ_lt_succ hd))
  | fullBand _ ih =>
      intro hd
      exact volume_eq_zero_of_null_prefix (prefixProjection_fullBand _).le
        (ih (Nat.lt_of_succ_lt_succ hd))

namespace OMinStructure

variable {S : OMinStructure} [DefinableRealField S] {n : ℕ} {A : Set (Rn n)}

/-- Definable sets are Borel measurable. -/
theorem measurableSet_of_definable (hA : S.Definable A) : MeasurableSet A := by
  obtain ⟨L, hL, he⟩ := S.exists_locallyClosed_pieces hA
  rw [he]
  apply MeasurableSet.sUnion L.finite_toSet.countable
  intro C hC
  obtain ⟨U, Z, hU, hZ, he⟩ := (hL C hC).2
  rw [he]
  exact hU.measurableSet.inter hZ.measurableSet

/-- A definable subset of `Rn n` whose dimension is below `n` is null. -/
theorem volume_eq_zero_of_dim_lt (hA : S.Definable A) (hDim : S.dim A < (n : WithBot ℕ)) :
    volume A = 0 := by
  obtain ⟨D, hAdapt, hCyl⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
  let I := {c : CellOf S.Definable n // c ∈ D.cells ∧ c.carrier ⊆ A}
  haveI : Countable I := (D.cells.finite_toSet.subset (show {c | c ∈ D.cells ∧ c.carrier ⊆ A} ⊆
    {c | c ∈ D.cells} from fun _ hc => hc.1)).countable.to_subtype
  have hCover : A ⊆ ⋃ c : I, c.val.carrier := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := D.cover x
    have hSub : c.carrier ⊆ A :=
      (hAdapt A (by simp) c hc).resolve_right (fun hdis => disjoint_left.mp hdis hxc hx)
    exact mem_iUnion.mpr ⟨⟨c, hc, hSub⟩, hxc⟩
  apply measure_mono_null hCover
  apply measure_iUnion_null_iff.mpr
  intro c
  have hCell := hCyl c.val c.property.1
  have hcDim := (S.dim_mono c.property.2).trans_lt hDim
  rw [hCell.dim_eq] at hcDim
  exact hCell.volume_eq_zero_of_shape_dim_lt (WithBot.coe_lt_coe.mp hcDim)

/-- For a definable set, Lebesgue nullity is equivalent to having dimension
strictly below the ambient dimension. -/
theorem volume_eq_zero_iff_dim_lt (hA : S.Definable A) :
    volume A = 0 ↔ S.dim A < (n : WithBot ℕ) := by
  refine ⟨?_, volume_eq_zero_of_dim_lt hA⟩
  intro hNull
  apply (S.dim_lt_ambient_iff hA).mpr
  apply not_nonempty_iff_eq_empty.mp
  intro hInterior
  exact (isOpen_interior.measure_pos volume hInterior).ne'
    (measure_mono_null interior_subset hNull)

end OMinStructure

end LeanOMIN
