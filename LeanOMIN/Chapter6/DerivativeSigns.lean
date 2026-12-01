import LeanOMIN.Chapter6.SecantSlope

open Set Filter Topology

namespace LeanOMIN

private theorem eventually_pos_slope_of_limit {f : ℝ → ℝ} {x : ℝ} {L : EReal} {F : Filter ℝ}
    (hL : 0 < L) (hf : Tendsto (fun y => (slope f x y : EReal)) F (𝓝 L)) :
    ∀ᶠ y in F, 0 < slope f x y := by
  have h := hf.eventually (Ioi_mem_nhds hL)
  simpa only [mem_Ioi, ← EReal.coe_zero, EReal.coe_lt_coe_iff] using h

/-- Coste 6.2 for right derivatives. Strictly positive right extended-real
derivatives force a continuous function to be strictly increasing. -/
theorem strictMonoOn_of_pos_rightDerivative_EReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hRight : ∀ x ∈ Ioo a b, ∃ L : EReal, 0 < L ∧
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[>] x) (𝓝 L)) : StrictMonoOn f (Ioo a b) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
  have noMax (z : ℝ) (hz : z ∈ Icc x y) (hzy : z < y) : ¬ IsMaxOn f (Icc x y) z := by
    intro hMax
    obtain ⟨L, hL, hLim⟩ := hRight z (hsub hz)
    have hPos := eventually_pos_slope_of_limit hL hLim
    have hY : ∀ᶠ w in 𝓝[>] z, w < y := nhdsWithin_le_nhds (Iio_mem_nhds hzy)
    have hZ : ∀ᶠ w in 𝓝[>] z, z < w := self_mem_nhdsWithin
    obtain ⟨w, hzw, hwy, hw⟩ := (hZ.and (hY.and hPos)).exists
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hzw)] at hw
    have hwI : w ∈ Icc x y := ⟨hz.1.trans hzw.le, hwy.le⟩
    exact (not_lt_of_ge ((isMaxOn_iff.mp hMax) w hwI)) (sub_pos.mp hw)
  obtain ⟨z, hz, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) (hf.mono hsub)
  have hzy : z = y := hz.2.antisymm (le_of_not_gt fun h => noMax z hz h hMax)
  subst z
  by_contra h
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
  exact noMax x hxI hxy (isMaxOn_iff.mpr fun w hw => ((isMaxOn_iff.mp hMax) w hw).trans (le_of_not_gt h))

/-- Coste 6.2 for left derivatives. Strictly positive left extended-real
derivatives force a continuous function to be strictly increasing. -/
theorem strictMonoOn_of_pos_leftDerivative_EReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hLeft : ∀ x ∈ Ioo a b, ∃ L : EReal, 0 < L ∧
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[<] x) (𝓝 L)) : StrictMonoOn f (Ioo a b) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
  have noMin (z : ℝ) (hz : z ∈ Icc x y) (hxz : x < z) : ¬ IsMinOn f (Icc x y) z := by
    intro hMin
    obtain ⟨L, hL, hLim⟩ := hLeft z (hsub hz)
    have hPos := eventually_pos_slope_of_limit hL hLim
    have hX : ∀ᶠ w in 𝓝[<] z, x < w := nhdsWithin_le_nhds (Ioi_mem_nhds hxz)
    have hZ : ∀ᶠ w in 𝓝[<] z, w < z := self_mem_nhdsWithin
    obtain ⟨w, hxw, hwz, hw⟩ := (hX.and (hZ.and hPos)).exists
    rw [slope_def_field] at hw
    have hNum : f w - f z < 0 :=
      ((div_pos_iff.mp hw).resolve_left fun h => (not_lt_of_ge (sub_neg.mpr hwz).le) h.2).1
    have hwI : w ∈ Icc x y := ⟨hxw.le, hwz.le.trans hz.2⟩
    exact (not_lt_of_ge ((isMinOn_iff.mp hMin) w hwI)) (sub_neg.mp hNum)
  obtain ⟨z, hz, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) (hf.mono hsub)
  have hxz : x = z := hz.1.antisymm (le_of_not_gt fun h => noMin z hz h hMin)
  subst z
  by_contra h
  have hyI : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
  exact noMin y hyI hxy (isMinOn_iff.mpr fun w hw => (le_of_not_gt h).trans ((isMinOn_iff.mp hMin) w hw))

end LeanOMIN
