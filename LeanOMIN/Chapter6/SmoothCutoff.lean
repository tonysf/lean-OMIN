import LeanOMIN.Ominimal.RealField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Function Filter
open scoped Topology

namespace LeanOMIN

private noncomputable def positivePartPow (r : ℕ) (x : ℝ) : ℝ :=
  max x 0 ^ (r + 1)

private theorem hasDerivAt_positivePartPow_succ (r : ℕ) (x : ℝ) :
    HasDerivAt (positivePartPow (r + 1)) ((r + 2 : ℕ) * positivePartPow r x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : positivePartPow (r + 1) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      simp [positivePartPow, max_eq_right (show y ≤ 0 from (show y < 0 from hy).le)]
    simpa [positivePartPow, max_eq_right hx.le] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  · have hNonnegative : Continuous (positivePartPow r) := (continuous_id.max continuous_const).pow _
    have hAt : ContinuousAt (positivePartPow r) (0 : ℝ) := hNonnegative.continuousAt
    have hTend : Tendsto (positivePartPow r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa only [positivePartPow, max_self, zero_pow (Nat.succ_ne_zero _)] using h
    have h0r : positivePartPow r 0 = 0 := by simp [positivePartPow]
    have h0s : positivePartPow (r + 1) 0 = 0 := by simp [positivePartPow]
    rw [h0r, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine hTend.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht
    have ht0 : t ≠ 0 := ht
    rw [slope_def_field, h0s, sub_zero, sub_zero]
    rcases le_total t 0 with hNeg | hPos
    · simp [positivePartPow, max_eq_right hNeg]
    · simp only [positivePartPow, max_eq_left hPos, pow_succ' _ (r + 1)]
      field_simp
  · have he : positivePartPow (r + 1) =ᶠ[𝓝 x] fun y => y ^ (r + 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact congrArg (fun t : ℝ => t ^ (r + 2)) (max_eq_left (le_of_lt hy))
    have h := (hasDerivAt_pow (r + 2) x).congr_of_eventuallyEq he
    simpa only [positivePartPow, max_eq_left hx.le, Nat.add_sub_cancel] using h

private theorem contDiff_positivePartPow (r : ℕ) : ContDiff ℝ r (positivePartPow r) := by
  induction r with
  | zero =>
    exact contDiff_zero.mpr ((continuous_id.max continuous_const).pow _)
  | succ r ih =>
    change ContDiff ℝ ((r : WithTop ℕ∞) + 1) (positivePartPow (r + 1))
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_positivePartPow_succ r x).differentiableAt, by simp, ?_⟩
    rw [show deriv (positivePartPow (r + 1)) = fun x => (r + 2 : ℕ) * positivePartPow r x from
      funext fun x => (hasDerivAt_positivePartPow_succ r x).deriv]
    exact contDiff_const.mul ih

private theorem definableMap_positivePartPow (S : OMinStructure) (r : ℕ) :
    S.DefinableMap (univ : Set ℝ) (positivePartPow r) := by
  have hId : S.DefinableMap (univ : Set ℝ) id := by
    simpa only [id_eq, one_mul, add_zero] using S.definableRealAffine 1 0
  have hMax : S.DefinableMap (univ : Set ℝ) (fun x => max x 0) := by
    have he : (fun x : ℝ => max x 0) = fun x => (x + |x|) * (1 / 2) := by
      funext x
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]
        ring
      · rw [max_eq_left h, abs_of_nonneg h]
        ring
    rw [he]
    exact OMinStructure.definableMap_mul (OMinStructure.definableMap_add hId S.definableAbs)
      (S.definable_const _ (1 / 2 : ℝ) S.definable_univ)
  have hPow (j : ℕ) : S.DefinableMap (univ : Set ℝ) (fun x => max x 0 ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using S.definable_const (univ : Set ℝ) (1 : ℝ) S.definable_univ
    | succ j ih => simpa only [pow_succ] using OMinStructure.definableMap_mul ih hMax
  exact hPow (r + 1)

/-- A definable step from zero to one with any prescribed finite smoothness
order. It is constant on the two complementary half-lines. -/
noncomputable def smoothStep (r : ℕ) (x : ℝ) : ℝ :=
  positivePartPow r x / (positivePartPow r x + positivePartPow r (1 - x))

private theorem positivePartPow_nonnegative (r : ℕ) (x : ℝ) : 0 ≤ positivePartPow r x :=
  pow_nonneg (le_max_right _ _) _

private theorem positivePartPow_positive (r : ℕ) {x : ℝ} (hx : 0 < x) : 0 < positivePartPow r x :=
  pow_pos (hx.trans_le (le_max_left _ _)) _

private theorem smoothStep_denominator_positive (r : ℕ) (x : ℝ) :
    0 < positivePartPow r x + positivePartPow r (1 - x) := by
  rcases le_or_gt x 0 with h | h
  · exact add_pos_of_nonneg_of_pos (positivePartPow_nonnegative r x)
      (positivePartPow_positive r (by linarith))
  · exact add_pos_of_pos_of_nonneg (positivePartPow_positive r h) (positivePartPow_nonnegative r _)

theorem contDiff_smoothStep (r : ℕ) : ContDiff ℝ r (smoothStep r) := by
  have h := contDiff_positivePartPow r
  have hRev : ContDiff ℝ r (fun x => positivePartPow r (1 - x)) :=
    h.comp (contDiff_const.sub contDiff_id)
  exact h.div (h.add hRev) (fun x => (smoothStep_denominator_positive r x).ne')

theorem OMinStructure.definableMap_smoothStep (S : OMinStructure) (r : ℕ) :
    S.DefinableMap (univ : Set ℝ) (smoothStep r) := by
  have h := definableMap_positivePartPow S r
  have hRev : S.DefinableMap (univ : Set ℝ) (fun x : ℝ => 1 - x) := by
    simpa only [neg_one_mul, sub_eq_neg_add] using S.definableRealAffine (-1) 1
  exact OMinStructure.definableMap_div h
    (OMinStructure.definableMap_add h (S.definable_comp hRev h (mapsTo_univ _ _)))
    (fun x _ => (smoothStep_denominator_positive r x).ne')

theorem smoothStep_nonneg (r : ℕ) (x : ℝ) : 0 ≤ smoothStep r x :=
  div_nonneg (positivePartPow_nonnegative r x) (smoothStep_denominator_positive r x).le

theorem smoothStep_le_one (r : ℕ) (x : ℝ) : smoothStep r x ≤ 1 := by
  unfold smoothStep
  exact (div_le_one₀ (smoothStep_denominator_positive r x)).mpr
    (le_add_of_nonneg_right (positivePartPow_nonnegative r _))

theorem smoothStep_eq_zero_iff (r : ℕ) (x : ℝ) : smoothStep r x = 0 ↔ x ≤ 0 := by
  constructor
  · intro h
    by_contra! hPos
    exact (div_pos (positivePartPow_positive r hPos) (smoothStep_denominator_positive r x)).ne' h
  · intro h
    simp [smoothStep, positivePartPow, max_eq_right h]

theorem smoothStep_eq_one (r : ℕ) {x : ℝ} (hx : 1 ≤ x) : smoothStep r x = 1 := by
  have he : positivePartPow r (1 - x) = 0 := by
    simp [positivePartPow, max_eq_right (sub_nonpos.mpr hx)]
  rw [smoothStep, he, add_zero, div_self (positivePartPow_positive r (zero_lt_one.trans_le hx)).ne']

theorem smoothStep_eq_pow_div_on_Icc (r : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStep r x = x ^ (r + 1) / (x ^ (r + 1) + (1 - x) ^ (r + 1)) := by
  simp only [smoothStep, positivePartPow, max_eq_left hx.1, max_eq_left (sub_nonneg.mpr hx.2)]

theorem strictMonoOn_smoothStep (r : ℕ) : StrictMonoOn (smoothStep r) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hA : positivePartPow r x < positivePartPow r y := by
    rw [positivePartPow, positivePartPow, max_eq_left hx.1, max_eq_left hy.1]
    exact pow_lt_pow_left₀ hxy hx.1 (Nat.succ_ne_zero r)
  have hB : positivePartPow r (1 - y) ≤ positivePartPow r (1 - x) := by
    rw [positivePartPow, positivePartPow, max_eq_left (sub_nonneg.mpr hy.2),
      max_eq_left (sub_nonneg.mpr hx.2)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy.le 1) _
  have hBPos : 0 < positivePartPow r (1 - x) :=
    positivePartPow_positive r (sub_pos.mpr (hxy.trans_le hy.2))
  have hCross : positivePartPow r x * positivePartPow r (1 - y) <
      positivePartPow r y * positivePartPow r (1 - x) :=
    (mul_le_mul_of_nonneg_left hB (positivePartPow_nonnegative r x)).trans_lt
      (mul_lt_mul_of_pos_right hA hBPos)
  rw [smoothStep, smoothStep, div_lt_div_iff₀ (smoothStep_denominator_positive r x)
    (smoothStep_denominator_positive r y)]
  nlinarith only [hCross]

/-- Coste Exercise 6.13. An explicit smooth definable cutoff at any
translated unit interval. -/
theorem OMinStructure.smoothStep_sub (S : OMinStructure) (r : ℕ) (a : ℝ) :
    S.DefinableMap (univ : Set ℝ) (fun x => smoothStep r (x - a)) ∧
      ContDiff ℝ r (fun x => smoothStep r (x - a)) ∧
      (∀ x ≤ a, smoothStep r (x - a) = 0) ∧
      StrictMonoOn (fun x => smoothStep r (x - a)) (Icc a (a + 1)) ∧
      ∀ x ≥ a + 1, smoothStep r (x - a) = 1 := by
  have hTrans : S.DefinableMap (univ : Set ℝ) (fun x => x - a) := by
    simpa only [one_mul, sub_eq_add_neg] using S.definableRealAffine 1 (-a)
  refine ⟨S.definable_comp hTrans (S.definableMap_smoothStep r) (mapsTo_univ _ _),
    (contDiff_smoothStep r).comp (contDiff_id.sub contDiff_const), ?_, ?_, ?_⟩
  · exact fun x hx => (smoothStep_eq_zero_iff r _).mpr (sub_nonpos.mpr hx)
  · intro x hx y hy hxy
    exact strictMonoOn_smoothStep r ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
      ⟨sub_nonneg.mpr hy.1, by linarith [hy.2]⟩ (sub_lt_sub_right hxy a)
  · intro x hx
    exact smoothStep_eq_one r (by linarith)

end LeanOMIN
