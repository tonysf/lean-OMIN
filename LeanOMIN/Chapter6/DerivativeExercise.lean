import LeanOMIN.Chapter6.DerivativeSigns

open Set Filter Topology

namespace LeanOMIN

/-- Coste Exercise 6.3 under the continuity assumption of Lemma 6.2.
The lower barrier is valid at every endpoint in the interval, so its
extended-real supremum is the right endpoint, including an infinite one. -/
theorem sSup_lowerBarrier_eq_sSup_of_pos_leftDerivative_EReal
    {I : Set ℝ} (hOpen : IsOpen I) (hI : OrdConnected I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I)
    (hLeft : ∀ x ∈ I, ∃ L : EReal, 0 < L ∧
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[<] x) (𝓝 L))
    {x : ℝ} (hx : x ∈ I) :
    sSup ((fun y : ℝ => (y : EReal)) '' {y ∈ I | ∀ z ∈ Icc x y, f x ≤ f z}) =
      sSup ((fun y : ℝ => (y : EReal)) '' I) := by
  have hStrict : StrictMonoOn f I := by
    intro p hp q hq hpq
    obtain ⟨l, u, hp', hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hOpen.mem_nhds hp)
    obtain ⟨l', u', hq', ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hOpen.mem_nhds hq)
    obtain ⟨a, hal, hap⟩ := exists_between hp'.1
    obtain ⟨b, hqb, hbu⟩ := exists_between hq'.2
    have ha := hs ⟨hal, hap.trans hp'.2⟩
    have hb := ht ⟨hq'.1.trans hqb, hbu⟩
    have hSub : Ioo a b ⊆ I := fun _ hz => hI.out' ha hb ⟨hz.1.le, hz.2.le⟩
    exact strictMonoOn_of_pos_leftDerivative_EReal (hf.mono hSub)
      (fun z hz => hLeft z (hSub hz)) ⟨hap, hpq.trans hqb⟩ ⟨hap.trans hpq, hqb⟩ hpq
  have hEq : {y ∈ I | ∀ z ∈ Icc x y, f x ≤ f z} = I := by
    ext y
    refine ⟨And.left, fun hy => ⟨hy, ?_⟩⟩
    intro z hz
    exact hStrict.monotoneOn hx (hI.out' hx hy hz) hz.1
  rw [hEq]

private noncomputable def downwardRightJump (x : ℝ) : ℝ := if x ≤ 0 then x else x - 1

/-- A downward jump immediately to the right of a point can be invisible
to all left derivatives. -/
theorem exists_leftSlope_one_not_monotone :
    ∃ f : ℝ → ℝ, (∀ x, Tendsto (fun y => (slope f x y : EReal)) (𝓝[<] x) (𝓝 1)) ∧
      ¬ Monotone f := by
  refine ⟨downwardRightJump, fun x => ?_, ?_⟩
  · refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : EReal)) (𝓝[<] x) (𝓝 1)).congr' ?_
    by_cases hx : x ≤ 0
    · filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x)] with y hy
      have hyx : y < x := hy
      simp only [slope_def_field, downwardRightJump, if_pos hx, if_pos (hyx.le.trans hx),
        div_self (sub_ne_zero.mpr hyx.ne), EReal.coe_one]
    · have hPos : ∀ᶠ y in 𝓝[<] x, 0 < y :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hx))
      filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x), hPos] with y hy hyPos
      have hyx : y < x := hy
      have hDiff : (y - 1) - (x - 1) = y - x := by ring
      simp only [slope_def_field, downwardRightJump, if_neg hx, if_neg (not_le_of_gt hyPos),
        hDiff, div_self (sub_ne_zero.mpr hyx.ne), EReal.coe_one]
  · intro hMono
    have h := hMono (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num [downwardRightJump] at h

end LeanOMIN
