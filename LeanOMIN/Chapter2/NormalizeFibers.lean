import LeanOMIN.Chapter2.FiberImage
import LeanOMIN.Ominimal.RealField
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

open Set

namespace LeanOMIN

/-- A real-field map that sends the real line onto the open interval `(-1,1)`. -/
noncomputable def realToOpenUnitInterval (x : ℝ) : ℝ :=
  x / (1 + |x|)

theorem realToOpenUnitInterval_mem (x : ℝ) :
    realToOpenUnitInterval x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + |x| := (abs_nonneg x).trans_lt (lt_one_add _)
  apply abs_lt.mp
  rw [realToOpenUnitInterval, abs_div, abs_of_pos hpos]
  exact (div_lt_one hpos).mpr (lt_one_add _)

theorem strictMono_realToOpenUnitInterval : StrictMono realToOpenUnitInterval := by
  apply strictMono_of_odd_strictMonoOn_nonneg
  · intro x
    simp only [realToOpenUnitInterval, abs_neg, neg_div]
  · rintro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    simp [realToOpenUnitInterval, abs_of_nonneg hx, abs_of_nonneg hy, mul_add, mul_comm x y,
      div_lt_div_iff₀, hx.trans_lt (lt_one_add _), hy.trans_lt (lt_one_add _), hxy]

/-- The explicit interval map is an order isomorphism, with inverse `t / (1 - |t|)`. -/
noncomputable def realOpenUnitIntervalOrderIso : ℝ ≃o Set.Ioo (-1 : ℝ) 1 := by
  let f : ℝ → Set.Ioo (-1 : ℝ) 1 := fun x => ⟨realToOpenUnitInterval x, realToOpenUnitInterval_mem x⟩
  have hf : StrictMono f := strictMono_realToOpenUnitInterval.codRestrict _
  refine StrictMono.orderIsoOfRightInverse f hf (fun t => (t : ℝ) / (1 - |(t : ℝ)|)) ?_
  intro t
  apply Subtype.ext
  have hpos : 0 < 1 - |(t : ℝ)| := sub_pos.mpr (abs_lt.mpr t.property)
  change realToOpenUnitInterval ((t : ℝ) / (1 - |(t : ℝ)|)) = t.val
  simp [realToOpenUnitInterval, field, abs_div, abs_of_pos hpos]

theorem OMinStructure.definable_realToOpenUnitInterval (S : OMinStructure) [DefinableRealField S] :
    S.DefinableMap (Set.univ : Set ℝ) realToOpenUnitInterval := by
  have hid : S.DefinableMap (Set.univ : Set ℝ) (fun x => x) := by
    simpa only [one_mul, add_zero] using S.definableRealAffine 1 0
  have hone : S.DefinableMap (Set.univ : Set ℝ) (fun _ => (1 : ℝ)) :=
    S.definable_const _ 1 S.definable_univ
  have hdenom : S.DefinableMap (Set.univ : Set ℝ) (fun x => 1 + |x|) :=
    OMinStructure.definableMap_add hone S.definableAbs
  exact OMinStructure.definableMap_div hid hdenom
    (fun x _ => ((abs_nonneg x).trans_lt (lt_one_add _)).ne')

/-- In the Uniform Finiteness induction, it suffices to bound finite fibers in `(-1,1)`. -/
theorem OMinStructure.uniformFiniteness_of_unitFibers (S : OMinStructure) [DefinableRealField S]
    {m : ℕ}
    (bounded : ∀ {B : Set (Rn (m + 1))}, S.Definable B →
      (∀ (x : Rn m) (t : ℝ), Fin.append x (scalarToRn1 t) ∈ B → t ∈ Set.Ioo (-1 : ℝ) 1) →
      (∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ B}) →
      ∃ k : ℕ, ∀ x : Rn m, Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ B} ≤ k)
    {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ x : Rn m, Finite {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}) :
    ∃ k : ℕ, ∀ x : Rn m, Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A} ≤ k := by
  have hB := S.definableFiberImage hA S.definable_realToOpenUnitInterval
  have hrange (x : Rn m) (t : ℝ) (ht : Fin.append x (scalarToRn1 t) ∈
      fiberImage A realToOpenUnitInterval) : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    obtain ⟨s, -, rfl⟩ := fin_append_mem_fiberImage.mp ht
    exact realToOpenUnitInterval_mem s
  have hfinite x := (fiberImage_finite_iff strictMono_realToOpenUnitInterval.injective x).2 (hfin x)
  obtain ⟨k, hk⟩ := bounded hB hrange hfinite
  refine ⟨k, fun x => ?_⟩
  simpa only [fiberImage_card strictMono_realToOpenUnitInterval.injective] using hk x

end LeanOMIN
