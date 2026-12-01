import LeanOMIN.Chapter6.DefinableTangents
import LeanOMIN.Chapter6.DefinableSquareRoot
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace NormalAdditionC1

private noncomputable def cusp (x : ℝ) : ℝ := x * Real.sqrt |x|

private theorem hasDerivAt_cusp (x : ℝ) :
    HasDerivAt cusp ((3 / 2 : ℝ) * Real.sqrt |x|) x := by
  by_cases hx : x = 0
  · subst x
    have hc : Continuous (fun t : ℝ => Real.sqrt |t|) :=
      Real.continuous_sqrt.comp continuous_abs
    have hc₀ : ContinuousAt (fun t : ℝ => Real.sqrt |t|) 0 := hc.continuousAt
    have h : Tendsto (fun t : ℝ => Real.sqrt |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [abs_zero, Real.sqrt_zero] using
        hc₀.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [abs_zero, Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [slope_def_field, cusp, zero_mul, sub_zero]
    field_simp
  · obtain ⟨a, ha, hax⟩ : ∃ a : ℝ, HasDerivAt (fun t : ℝ => |t|) a x ∧ a * x = |x| := by
      rcases lt_or_gt_of_ne hx with hNeg | hPos
      · exact ⟨-1, hasDerivAt_abs_neg hNeg, by rw [abs_of_neg hNeg, neg_one_mul]⟩
      · exact ⟨1, hasDerivAt_abs_pos hPos, by rw [abs_of_pos hPos, one_mul]⟩
    have hAbs : |x| ≠ 0 := abs_ne_zero.mpr hx
    have hSqrt : Real.sqrt |x| ≠ 0 := (Real.sqrt_pos_of_pos (abs_pos.mpr hx)).ne'
    have hFrac : x * (a / (2 * Real.sqrt |x|)) = (1 / 2 : ℝ) * Real.sqrt |x| := by
      rw [← mul_div_assoc, mul_comm x a, hax]
      apply (div_eq_iff (mul_ne_zero (by norm_num) hSqrt)).mpr
      calc
        |x| = Real.sqrt |x| * Real.sqrt |x| := (Real.mul_self_sqrt (abs_nonneg x)).symm
        _ = (1 / 2 : ℝ) * Real.sqrt |x| * (2 * Real.sqrt |x|) := by ring
    have h := (hasDerivAt_id x).mul (ha.sqrt hAbs)
    change HasDerivAt cusp (1 * Real.sqrt |x| + x * (a / (2 * Real.sqrt |x|))) x at h
    rw [hFrac] at h
    convert h using 1
    ring

private theorem contDiff_cusp : ContDiff ℝ 1 cusp := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_cusp x).differentiableAt, ?_⟩
  have he : deriv cusp = fun x => (3 / 2 : ℝ) * Real.sqrt |x| :=
    funext fun x => (hasDerivAt_cusp x).deriv
  rw [he]
  exact continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)

private theorem definableMap_cusp (S : OMinStructure) :
    S.DefinableMap (univ : Set ℝ) cusp := by
  have hId : S.DefinableMap (univ : Set ℝ) id := by
    simpa only [id_eq, one_mul, add_zero] using S.definableRealAffine 1 0
  have hSqrt := S.definable_comp S.definableAbs S.definableMap_sqrtOn_nonnegative
    (fun x _ => abs_nonneg x)
  exact OMinStructure.definableMap_mul hId hSqrt

private noncomputable def cuspRn (z : Rn 1) : Rn 1 := scalarToRn1 (cusp (rn1ToScalar z))

private theorem definableMap_cuspRn (S : OMinStructure) :
    S.DefinableMap (univ : Set (Rn 1)) cuspRn :=
  S.definableMap_scalarToRn1_iff.mpr
    (S.definable_comp (S.definableCoordinateEval 0) (definableMap_cusp S) (mapsTo_univ _ _))

private theorem contDiff_cuspRn : ContDiff ℝ 1 cuspRn :=
  contDiff_pi.mpr fun _ => contDiff_cusp.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff

private noncomputable def cuspChart (S : OMinStructure) :
    SmoothCellChart S 1 1 (graphCell (univ : Set (Rn 1)) cuspRn) :=
  (SmoothCellChart.ofIsOpen S 1 S.definable_univ isOpen_univ).graph
    (definableMap_cuspRn S) contDiff_cuspRn.contDiffOn

private def pair2 (a b : ℝ) : Rn 2 := Fin.append (scalarToRn1 a) (scalarToRn1 b)

@[simp] private theorem pair2_zero (a b : ℝ) : pair2 a b 0 = a := rfl
@[simp] private theorem pair2_one (a b : ℝ) : pair2 a b 1 = b := rfl

private theorem continuous_pair2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s => pair2 (f s) (g s)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

private noncomputable def cuspParam (s : ℝ) : Rn 2 := pair2 s (cusp s)

private theorem hasDerivAt_cuspParam (s : ℝ) :
    HasDerivAt cuspParam (pair2 1 ((3 / 2 : ℝ) * Real.sqrt |s|)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id s
  · exact hasDerivAt_cusp s

private theorem cuspParam_mem (s : ℝ) : cuspParam s ∈ graphCell (univ : Set (Rn 1)) cuspRn :=
  fin_append_mem_graphCell.mpr ⟨mem_univ _, rfl⟩

private theorem cuspParam_zero : cuspParam 0 = 0 := by
  funext i
  fin_cases i <;> simp [cuspParam, cusp]

private theorem cuspChart_fderiv (S : OMinStructure) (s : ℝ) (u : Rn 1) :
    fderiv ℝ (cuspChart S).param ((cuspChart S).coord (cuspParam s)) u =
      u 0 • pair2 1 ((3 / 2 : ℝ) * Real.sqrt |s|) := by
  let L : Rn 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have hDeriv := (hasDerivAt_cuspParam s).hasFDerivAt.comp (scalarToRn1 s)
    (L.hasFDerivAt (x := scalarToRn1 s))
  have hParam : cuspParam ∘ (L : Rn 1 → ℝ) = (cuspChart S).param := by
    funext z
    change Fin.append (scalarToRn1 (rn1ToScalar z)) (cuspRn z) = Fin.append z (cuspRn z)
    rw [scalarToRn1_rn1ToScalar]
  have hCoord : (cuspChart S).coord (cuspParam s) = scalarToRn1 s := by
    have he : (cuspChart S).param (scalarToRn1 s) = cuspParam s := rfl
    rw [← he]
    exact (cuspChart S).leftInvOn_coord (show scalarToRn1 s ∈ (cuspChart S).domain from mem_univ _)
  rw [hCoord, ← hParam, hDeriv.fderiv]
  rfl

private theorem cuspChart_normal (S : OMinStructure) {s a b : ℝ}
    (h : a + b * ((3 / 2 : ℝ) * Real.sqrt |s|) = 0) :
    (cuspParam s, pair2 a b) ∈ (cuspChart S).normalBundle := by
  refine ⟨cuspParam_mem _, ?_⟩
  change ∀ w ∈ LinearMap.range (fderiv ℝ (cuspChart S).param ((cuspChart S).coord (cuspParam s))).toLinearMap,
    dotProduct (pair2 a b) w = 0
  rintro _ ⟨u, rfl⟩
  change dotProduct (pair2 a b) (fderiv ℝ (cuspChart S).param ((cuspChart S).coord (cuspParam s)) u) = 0
  rw [cuspChart_fderiv]
  simp only [dotProduct, Fin.sum_univ_two, pair2_zero, pair2_one, Pi.smul_apply, smul_eq_mul, mul_one]
  linear_combination u 0 * h

private theorem cusp_sq (s : ℝ) (hs : 0 ≤ s) : cusp (s ^ 2) = s ^ 3 := by
  rw [cusp, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hs]
  ring

private theorem cuspChart_collision (S : OMinStructure) {s : ℝ} (hs : 0 < s) :
    (pair2 (s ^ 2) (s ^ 3), pair2 (-(s ^ 2)) (2 * s / 3)) ∈ (cuspChart S).normalBundle ∧
      ((0 : Rn 2), pair2 0 (s ^ 3 + 2 * s / 3)) ∈ (cuspChart S).normalBundle := by
  constructor
  · have hPoint : cuspParam (s ^ 2) = pair2 (s ^ 2) (s ^ 3) := by rw [cuspParam, cusp_sq s hs.le]
    rw [← hPoint]
    apply cuspChart_normal
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hs.le]
    ring
  · rw [← cuspParam_zero]
    apply cuspChart_normal
    simp

/-- A closed definable `C^1` graph for which normal addition fails to be
injective on every neighborhood of a point of the zero section. -/
theorem exists_closed_graph_no_injective_zero_section_neighborhood (S : OMinStructure) :
    ∃ (A : Set (Rn 2)) (T : SmoothCellChart S 1 1 A),
      S.Definable A ∧ IsClosed A ∧ (0 : Rn 2) ∈ A ∧
      ∀ W : Set (Rn 2 × Rn 2), W ∈ 𝓝 ((0 : Rn 2), (0 : Rn 2)) →
        ¬ InjOn (fun p : Rn 2 × Rn 2 => p.1 + p.2) (T.normalBundle ∩ W) := by
  let T := cuspChart S
  have hClosed : IsClosed (graphCell (univ : Set (Rn 1)) cuspRn) := by
    let fst : Rn 2 → Rn 1 := fun z => (splitAtEquiv 1 1 z).1
    let snd : Rn 2 → Rn 1 := fun z => (splitAtEquiv 1 1 z).2
    have hFst : Continuous fst := continuous_pi fun i => continuous_apply (Fin.castAdd 1 i)
    have hSnd : Continuous snd := continuous_pi fun i => continuous_apply (Fin.natAdd 1 i)
    have hEq : graphCell (univ : Set (Rn 1)) cuspRn = {z | snd z = cuspRn (fst z)} := by
      ext z
      simp only [mem_graphCell, mem_univ, true_and, mem_setOf_eq, fst, snd]
    rw [hEq]
    exact isClosed_eq hSnd (contDiff_cuspRn.continuous.comp hFst)
  refine ⟨_, T, T.definable_carrier, hClosed, cuspParam_zero ▸ cuspParam_mem 0, ?_⟩
  intro W hW hInj
  let p (s : ℝ) := (pair2 (s ^ 2) (s ^ 3), pair2 (-(s ^ 2)) (2 * s / 3))
  let q (s : ℝ) := ((0 : Rn 2), pair2 0 (s ^ 3 + 2 * s / 3))
  have hLinear : Continuous (fun s : ℝ => 2 * s / 3) := (continuous_const.mul continuous_id).div_const _
  have hp : Continuous p :=
    (continuous_pair2 (continuous_id.pow 2) (continuous_id.pow 3)).prodMk
      (continuous_pair2 (continuous_id.pow 2).neg hLinear)
  have hq : Continuous q := continuous_const.prodMk
    (continuous_pair2 continuous_const ((continuous_id.pow 3).add hLinear))
  have hPairZero : pair2 0 0 = 0 := by simpa only [cuspParam, cusp, zero_mul] using cuspParam_zero
  have hpZero : p 0 = (0, 0) := by simp [p, hPairZero]
  have hqZero : q 0 = (0, 0) := by simp [q, hPairZero]
  have hpLim : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 ((0 : Rn 2), (0 : Rn 2))) :=
    hpZero ▸ hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hqLim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 ((0 : Rn 2), (0 : Rn 2))) :=
    hqZero ▸ hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hpW : ∀ᶠ s in 𝓝[>] (0 : ℝ), p s ∈ W := hpLim hW
  have hqW : ∀ᶠ s in 𝓝[>] (0 : ℝ), q s ∈ W := hqLim hW
  obtain ⟨s, hs, hpW, hqW⟩ := (hPos.and (hpW.and hqW)).exists
  obtain ⟨hpNormal, hqNormal⟩ := cuspChart_collision S hs
  have hEqual : (p s).1 + (p s).2 = (q s).1 + (q s).2 := by
    funext i
    fin_cases i <;> simp [p, q]
  have hEq := hInj ⟨hpNormal, hpW⟩ ⟨hqNormal, hqW⟩ hEqual
  have hBad : s ^ 2 = 0 := congrArg (fun z : Rn 2 × Rn 2 => z.1 0) hEq
  exact (pow_ne_zero 2 hs.ne') hBad

/-- Normal addition can fail to be locally injective on a definable
`C^1` graph. -/
theorem exists_graph_no_injective_zero_section_neighborhood (S : OMinStructure) :
    ∃ (A : Set (Rn 2)) (T : SmoothCellChart S 1 1 A), S.Definable A ∧ (0 : Rn 2) ∈ A ∧
      ∀ W : Set (Rn 2 × Rn 2), W ∈ 𝓝 ((0 : Rn 2), (0 : Rn 2)) →
        ¬ InjOn (fun p : Rn 2 × Rn 2 => p.1 + p.2) (T.normalBundle ∩ W) := by
  obtain ⟨A, T, hA, _, hZero, hObstruction⟩ :=
    exists_closed_graph_no_injective_zero_section_neighborhood S
  exact ⟨A, T, hA, hZero, hObstruction⟩

end NormalAdditionC1

end LeanOMIN
