import LeanOMIN.Chapter6.DefinableSquareRoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Function

namespace LeanOMIN

/-- A definable smooth diffeomorphism from the line to an interval. -/
structure SmoothIntervalChart (S : OMinStructure) (k : ℕ) (I : Set ℝ) where
  param : ℝ → ℝ
  coord : ℝ → ℝ
  definable_param : S.DefinableMap univ param
  definable_coord : S.DefinableMap I coord
  contDiff_param : ContDiff ℝ k param
  contDiffOn_coord : ContDiffOn ℝ k coord I
  param_mem : ∀ t, param t ∈ I
  leftInverse_coord : LeftInverse coord param
  rightInvOn_coord : RightInvOn coord param I

namespace SmoothIntervalChart

open OMinStructure

private theorem definableMap_realId (S : OMinStructure) :
    S.DefinableMap (univ : Set ℝ) id := by
  simpa only [one_mul, add_zero, id_eq] using S.definableRealAffine 1 0

/-- The identity chart of the whole line. -/
def full (S : OMinStructure) (k : ℕ) : SmoothIntervalChart S k univ where
  param := id
  coord := id
  definable_param := definableMap_realId S
  definable_coord := definableMap_realId S
  contDiff_param := contDiff_id
  contDiffOn_coord := contDiff_id.contDiffOn
  param_mem := mem_univ
  leftInverse_coord := fun _ => rfl
  rightInvOn_coord := fun _ _ => rfl

private noncomputable def positiveParam (t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + 4)) / 2

private noncomputable def positiveCoord (u : ℝ) : ℝ :=
  u - 1 / u

private theorem positiveParam_pos (t : ℝ) : 0 < positiveParam t := by
  have hrad : 0 ≤ t ^ 2 + 4 := by positivity
  have hsqrt := Real.sq_sqrt hrad
  have h : -t < Real.sqrt (t ^ 2 + 4) := by
    by_contra! h
    have hn := (Real.sqrt_nonneg _).trans h
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hn).mpr h
    nlinarith
  unfold positiveParam
  linarith

private theorem positiveCoord_leftInverse : LeftInverse positiveCoord positiveParam := by
  intro t
  let u := positiveParam t
  have hu : 0 < u := positiveParam_pos t
  have hrad : 0 ≤ t ^ 2 + 4 := by positivity
  have hpoly : u ^ 2 - t * u = 1 := by
    dsimp [u, positiveParam]
    nlinarith [Real.sq_sqrt hrad]
  have hrecip : 1 / u = u - t := by
    apply (div_eq_iff hu.ne').mpr
    nlinarith
  change u - 1 / u = t
  rw [hrecip]
  ring

private theorem positiveCoord_strictMonoOn : StrictMonoOn positiveCoord (Ioi 0) := by
  intro u hu v _ huv
  have h := one_div_lt_one_div_of_lt hu huv
  unfold positiveCoord
  linarith

private theorem definableMap_positiveParam (S : OMinStructure) :
    S.DefinableMap univ positiveParam := by
  have hId := definableMap_realId S
  have h4 := S.definable_const (univ : Set ℝ) (4 : ℝ) S.definable_univ
  have h2 := S.definable_const (univ : Set ℝ) (2 : ℝ) S.definable_univ
  have hRad : S.DefinableMap (univ : Set ℝ) (fun t => t ^ 2 + 4) := by
    simpa only [pow_two, id_eq] using definableMap_add (definableMap_mul hId hId) h4
  have hSqrt := S.definable_comp hRad S.definableMap_sqrtOn_nonnegative
    (fun t _ => show 0 ≤ t ^ 2 + 4 by positivity)
  exact definableMap_div (definableMap_add hId hSqrt) h2 (fun _ _ => by norm_num)

private theorem definableMap_positiveCoord (S : OMinStructure) :
    S.DefinableMap (Ioi 0) positiveCoord := by
  have hI := S.definableIoi 0
  have hId := S.definable_restrict (subset_univ (Ioi (0 : ℝ))) hI (definableMap_realId S)
  have h1 := S.definable_const (Ioi (0 : ℝ)) (1 : ℝ) hI
  exact definableMap_sub hId (definableMap_div h1 hId (fun _ ht => (mem_Ioi.mp ht).ne'))

/-- The positive ray is parametrized by the positive root of
`u² - t*u = 1`. Its inverse sends `u` to `u - 1/u`. -/
noncomputable def positive (S : OMinStructure) (k : ℕ) :
    SmoothIntervalChart S k (Ioi 0) where
  param := positiveParam
  coord := positiveCoord
  definable_param := definableMap_positiveParam S
  definable_coord := definableMap_positiveCoord S
  contDiff_param := by
    have hRad : ContDiff ℝ k (fun t : ℝ => t ^ 2 + 4) :=
      (contDiff_id.pow 2).add contDiff_const
    exact (contDiff_id.add (hRad.sqrt (fun _ => by positivity))).div contDiff_const
      (fun _ => by norm_num)
  contDiffOn_coord := contDiff_id.contDiffOn.sub
    (contDiffOn_const.div contDiff_id.contDiffOn (fun _ hu => (mem_Ioi.mp hu).ne'))
  param_mem := positiveParam_pos
  leftInverse_coord := positiveCoord_leftInverse
  rightInvOn_coord u hu := by
    apply positiveCoord_strictMonoOn.injOn (positiveParam_pos _) hu
    exact positiveCoord_leftInverse (positiveCoord u)

private noncomputable def shrinkPositive (u : ℝ) : ℝ :=
  u / (1 + u)

private noncomputable def expandUnit (v : ℝ) : ℝ :=
  v / (1 - v)

private theorem shrinkPositive_mem {u : ℝ} (hu : 0 < u) : shrinkPositive u ∈ Ioo 0 1 :=
  have hden := add_pos zero_lt_one hu
  ⟨div_pos hu hden, (div_lt_one hden).mpr (by linarith)⟩

private theorem expandUnit_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < expandUnit v :=
  div_pos hv.1 (sub_pos.mpr hv.2)

private theorem expandUnit_shrinkPositive {u : ℝ} (hu : 0 < u) :
    expandUnit (shrinkPositive u) = u := by
  have hden := (add_pos zero_lt_one hu).ne'
  have hsub := (sub_pos.mpr (shrinkPositive_mem hu).2).ne'
  change 1 - u / (1 + u) ≠ 0 at hsub
  unfold expandUnit shrinkPositive
  field_simp [hden, hsub]
  ring

private theorem shrinkPositive_expandUnit {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    shrinkPositive (expandUnit v) = v := by
  have hden := (sub_pos.mpr hv.2).ne'
  have hsum := (add_pos zero_lt_one (expandUnit_pos hv)).ne'
  change 1 + v / (1 - v) ≠ 0 at hsum
  unfold expandUnit shrinkPositive
  field_simp [hden, hsum]
  ring

private theorem definableMap_shrinkPositive (S : OMinStructure) :
    S.DefinableMap (Ioi 0) shrinkPositive := by
  have hI := S.definableIoi 0
  have hId := S.definable_restrict (subset_univ (Ioi (0 : ℝ))) hI (definableMap_realId S)
  have h1 := S.definable_const (Ioi (0 : ℝ)) (1 : ℝ) hI
  exact definableMap_div hId (definableMap_add h1 hId)
    (fun _ ht => (add_pos zero_lt_one (mem_Ioi.mp ht)).ne')

private theorem definableMap_expandUnit (S : OMinStructure) :
    S.DefinableMap (Ioo 0 1) expandUnit := by
  have hI := S.definableIoo 0 1
  have hId := S.definable_restrict (subset_univ (Ioo (0 : ℝ) 1)) hI (definableMap_realId S)
  have h1 := S.definable_const (Ioo (0 : ℝ) 1) (1 : ℝ) hI
  exact definableMap_div hId (definableMap_sub h1 hId) (fun _ ht => (sub_pos.mpr ht.2).ne')

/-- A smooth chart of the open unit interval, obtained from the positive ray
by the transformation `u ↦ u/(1+u)`. -/
noncomputable def unit (S : OMinStructure) (k : ℕ) :
    SmoothIntervalChart S k (Ioo 0 1) := by
  let P := positive S k
  have hP : MapsTo P.param univ (Ioi 0) := fun t _ => P.param_mem t
  have hQ : MapsTo expandUnit (Ioo 0 1) (Ioi 0) := fun _ h => expandUnit_pos h
  have hShrink : ContDiffOn ℝ k shrinkPositive (Ioi 0) :=
    contDiff_id.contDiffOn.div (contDiffOn_const.add contDiff_id.contDiffOn)
      (fun _ hu => (add_pos zero_lt_one (mem_Ioi.mp hu)).ne')
  have hExpand : ContDiffOn ℝ k expandUnit (Ioo 0 1) :=
    contDiff_id.contDiffOn.div (contDiffOn_const.sub contDiff_id.contDiffOn)
      (fun _ hv => (sub_pos.mpr hv.2).ne')
  refine ⟨shrinkPositive ∘ P.param, P.coord ∘ expandUnit,
    S.definable_comp P.definable_param (definableMap_shrinkPositive S) hP,
    S.definable_comp (definableMap_expandUnit S) P.definable_coord hQ,
    contDiffOn_univ.mp (hShrink.comp P.contDiff_param.contDiffOn hP),
    P.contDiffOn_coord.comp hExpand hQ, fun t => shrinkPositive_mem (P.param_mem t), ?_, ?_⟩
  · intro t
    simp only [comp_apply, expandUnit_shrinkPositive (P.param_mem t), P.leftInverse_coord t]
  · intro v hv
    simp only [comp_apply, P.rightInvOn_coord (hQ hv), shrinkPositive_expandUnit hv]

end SmoothIntervalChart

end LeanOMIN
