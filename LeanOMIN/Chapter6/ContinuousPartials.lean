import LeanOMIN.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Real

open Set Filter Topology
open scoped BigOperators ENNReal

namespace LeanOMIN

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The continuous linear map sending each coordinate vector to `v i`. -/
noncomputable def coordinateLinearMap (v : Fin n → F) : Rn n →L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ).smulRight (v i)

theorem coordinateLinearMap_apply (v : Fin n → F) (x : Rn n) :
    coordinateLinearMap v x = ∑ i, x i • v i := by
  simp [coordinateLinearMap]

@[simp]
theorem coordinateLinearMap_single (v : Fin n → F) (i : Fin n) :
    coordinateLinearMap v (Pi.single i (1 : ℝ)) = v i := by
  rw [coordinateLinearMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_smul]
  · simp

/-- A continuous linear map on a coordinate space is determined by its columns. -/
theorem coordinateLinearMap_reconstruct (L : Rn n →L[ℝ] F) :
    coordinateLinearMap (fun i => L (Pi.single i (1 : ℝ))) = L := by
  ext x
  rw [coordinateLinearMap_apply]
  have hsingle (i : Fin n) : x i • (Pi.single i (1 : ℝ) : Rn n) = Pi.single i (x i) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  simp_rw [← map_smul, hsingle, ← map_sum, Finset.univ_sum_single]

private theorem hasDerivAt_coordinateUpdate (x : Rn n) (i : Fin n) :
    HasDerivAt (fun t => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  let e : Rn n := Pi.single i (1 : ℝ)
  have hAffine (t : ℝ) :
      Function.update x i t = x + (t - x i) • e := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [e]
    · simp [Function.update_of_ne hj, e, Pi.single_eq_of_ne hj]
  simp_rw [hAffine]
  have hSmul : HasDerivAt (fun t : ℝ => (t - x i) • e) e (x i) := by
    simpa only [one_smul] using ((hasDerivAt_id' (x i)).sub_const (x i)).smul_const e
  simpa only [zero_add] using (hasDerivAt_const (x i) x).add hSmul

/-- A Fréchet derivative gives the derivative along each coordinate line. -/
theorem hasDerivAt_coordinateUpdate_of_hasFDerivAt {f : Rn n → F}
    {L : Rn n →L[ℝ] F} {x : Rn n} (hF : HasFDerivAt f L x) (i : Fin n) :
    HasDerivAt (fun t => f (Function.update x i t)) (L (Pi.single i (1 : ℝ))) (x i) :=
  hF.comp_hasDerivAt_of_eq (x i) (hasDerivAt_coordinateUpdate x i) (Function.update_eq_self i x).symm

private theorem hasDerivAt_coordinateLinearMap_update (v : Fin n → F) (x : Rn n) (i : Fin n) :
    HasDerivAt (fun t => coordinateLinearMap v (Function.update x i t)) (v i) (x i) := by
  simpa only [coordinateLinearMap_single] using
    hasDerivAt_coordinateUpdate_of_hasFDerivAt (coordinateLinearMap v).hasFDerivAt i

private theorem norm_sub_le_of_bounded_coordinatePartials {f : Rn n → F}
    {d : Fin n → Rn n → F} {x y : Rn n} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hy : y ∈ Metric.ball x r)
    (hDeriv : ∀ i z, z ∈ Metric.ball x r →
      HasDerivAt (fun t => f (Function.update z i t)) (d i z) (z i))
    (hBound : ∀ z ∈ Metric.ball x r, ∀ i, ‖d i z‖ ≤ C) :
    ‖f y - f x‖ ≤ (n : ℝ) * (C * ‖y - x‖) := by
  let p (k : ℕ) (j : Fin n) := if j.val < k then y j else x j
  have hDist : ∀ i, dist (y i) (x i) < r := (dist_pi_lt_iff hr).mp hy
  have hStep (k : ℕ) (hk : k < n) :
      ‖f (p (k + 1)) - f (p k)‖ ≤ C * ‖y - x‖ := by
    let i : Fin n := ⟨k, hk⟩
    let g (t : ℝ) := f (Function.update (p k) i t)
    have hStart : Function.update (p k) i (x i) = p k := by
      have hAt : p k i = x i := by simp [p, i]
      rw [← hAt, Function.update_eq_self]
    have hEnd : Function.update (p k) i (y i) = p (k + 1) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [p, i]
      · have hJ : j.val ≠ k := fun he => hj (Fin.ext he)
        have hIff : j.val < k + 1 ↔ j.val < k := by omega
        simp only [Function.update_of_ne hj, p, hIff]
    have hNear (t : ℝ) (ht : t ∈ uIcc (x i) (y i)) :
        Function.update (p k) i t ∈ Metric.ball x r := by
      apply (dist_pi_lt_iff hr).mpr
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact (Real.dist_right_le_of_mem_uIcc (uIcc_comm (x i) (y i) ▸ ht)).trans_lt (hDist i)
      · rw [Function.update_of_ne hj]
        by_cases hjk : j.val < k
        · simpa only [p, hjk, if_true] using hDist j
        · simpa only [p, hjk, if_false, dist_self] using hr
    have hg : ∀ t ∈ uIcc (x i) (y i),
        HasDerivWithinAt g (d i (Function.update (p k) i t)) (uIcc (x i) (y i)) t := by
      intro t ht
      apply HasDerivAt.hasDerivWithinAt
      simpa only [g, Function.update_self, Function.update_idem] using
        hDeriv i (Function.update (p k) i t) (hNear t ht)
    have hMVT := (convex_uIcc (𝕜 := ℝ) (x i) (y i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg (fun t ht => hBound _ (hNear t ht) i) left_mem_uIcc right_mem_uIcc
    calc
      ‖f (p (k + 1)) - f (p k)‖ ≤ C * ‖y i - x i‖ := by
        simpa only [g, hEnd, hStart] using hMVT
      _ ≤ C * ‖y - x‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i) hC
  have hSum (k : ℕ) (hk : k ≤ n) : ‖f (p k) - f x‖ ≤ (k : ℝ) * (C * ‖y - x‖) := by
    induction k with
    | zero =>
        have hZero : p 0 = x := funext fun _ => by simp [p]
        simp [hZero]
    | succ k ih =>
        calc
          ‖f (p (k + 1)) - f x‖ ≤ ‖f (p (k + 1)) - f (p k)‖ + ‖f (p k) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ C * ‖y - x‖ + (k : ℝ) * (C * ‖y - x‖) :=
            add_le_add (hStep k (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
          _ = ((k + 1 : ℕ) : ℝ) * (C * ‖y - x‖) := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  have hEnd : p n = y := funext fun i => by simp [p, i.isLt]
  simpa only [hEnd] using hSum n le_rfl

/-- Continuous coordinate partial derivatives give the Fréchet derivative at
every point of an open set. -/
theorem hasFDerivAt_of_continuous_coordinatePartials {U : Set (Rn n)} {f : Rn n → F}
    {D : Fin n → Rn n → F} (hU : IsOpen U)
    (hDeriv : ∀ i x, x ∈ U → HasDerivAt (fun t => f (Function.update x i t)) (D i x) (x i))
    (hD : ∀ i, ContinuousOn (D i) U) {x : Rn n} (hx : x ∈ U) :
    HasFDerivAt f (coordinateLinearMap (fun i => D i x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let C := ε / ((n : ℝ) + 1)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hC : 0 < C := div_pos hε hn
  have hBound (i : Fin n) : ∀ᶠ z in 𝓝 x, ‖D i z - D i x‖ ≤ C := by
    have hc := (hD i x hx).continuousAt (hU.mem_nhds hx)
    have hBall : ∀ᶠ z in 𝓝 x, D i z ∈ Metric.ball (D i x) C :=
      hc (Metric.ball_mem_nhds _ hC)
    filter_upwards [hBall] with z hz
    exact (by simpa only [Metric.mem_ball, dist_eq_norm] using hz : ‖D i z - D i x‖ < C).le
  have hNear : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ∀ i, ‖D i z - D i x‖ ≤ C :=
    Filter.Eventually.and (hU.mem_nhds hx) (Filter.eventually_all.mpr hBound)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let L := coordinateLinearMap (fun i => D i x)
  let g (z : Rn n) := f z - L z
  have hg (i : Fin n) (z : Rn n) (hz : z ∈ Metric.ball x r) :
      HasDerivAt (fun t => g (Function.update z i t)) (D i z - D i x) (z i) :=
    (hDeriv i z (hBall hz).1).sub (hasDerivAt_coordinateLinearMap_update _ z i)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hRemainder : f y - f x - L (y - x) = g y - g x := by
    dsimp [g]
    rw [map_sub]
    abel
  change ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖
  rw [hRemainder]
  calc
    ‖g y - g x‖ ≤ (n : ℝ) * (C * ‖y - x‖) :=
      norm_sub_le_of_bounded_coordinatePartials hr hC.le hy hg (fun z hz => (hBall hz).2)
    _ = ((n : ℝ) * C) * ‖y - x‖ := by rw [mul_assoc]
    _ ≤ ε * ‖y - x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        (n : ℝ) * C ≤ ((n : ℝ) + 1) * C := mul_le_mul_of_nonneg_right (by linarith) hC.le
        _ = ε := by dsimp [C]; field_simp

/-- On an open set, if the coordinate partials exist and are `C^k`, the
function is `C^(k + 1)`. -/
theorem contDiffOn_succ_of_contDiffOn_coordinatePartials (k : ℕ)
    {U : Set (Rn n)} {f : Rn n → F} {D : Fin n → Rn n → F} (hU : IsOpen U)
    (hDeriv : ∀ i x, x ∈ U → HasDerivAt (fun t => f (Function.update x i t)) (D i x) (x i))
    (hD : ∀ i, ContDiffOn ℝ k (D i) U) : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f U := by
  have hF (x : Rn n) (hx : x ∈ U) :
      HasFDerivAt f (coordinateLinearMap (fun i => D i x)) x :=
    hasFDerivAt_of_continuous_coordinatePartials hU hDeriv (fun i => (hD i).continuousOn) hx
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_congr (fun x hx => (hF x hx).fderiv)]
  apply contDiffOn_clm_apply.mpr
  intro y
  simp only [coordinateLinearMap_apply]
  exact ContDiffOn.sum (fun i _ => contDiffOn_const.smul (hD i))

theorem contDiffOn_one_of_continuous_coordinatePartials
    {U : Set (Rn n)} {f : Rn n → F} {D : Fin n → Rn n → F} (hU : IsOpen U)
    (hDeriv : ∀ i x, x ∈ U → HasDerivAt (fun t => f (Function.update x i t)) (D i x) (x i))
    (hD : ∀ i, ContinuousOn (D i) U) : ContDiffOn ℝ 1 f U := by
  simpa using contDiffOn_succ_of_contDiffOn_coordinatePartials 0 hU hDeriv
    (fun i => contDiffOn_zero.mpr (hD i))

end LeanOMIN
