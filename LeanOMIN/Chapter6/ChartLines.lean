import LeanOMIN.Chapter6.ContinuousPartials
import LeanOMIN.Chapter6.CoordinatePartials

open Set

namespace LeanOMIN.OMinStructure

/-- Every nonempty open part of a set contains a definable unit-speed
line segment in any coordinate direction. -/
theorem exists_definable_coordinateLine_of_interior_nonempty (S : OMinStructure) {d : ℕ}
    {E : Set (Rn d)} (hE : (interior E).Nonempty) (i : Fin d) :
    ∃ r > (0 : ℝ), ∃ line : ℝ → Rn d,
      S.DefinableMap (Ioo 0 r) line ∧ MapsTo line (Ioo 0 r) E ∧
      ∀ s : ℝ, HasDerivAt line (Pi.single i (1 : ℝ)) s := by
  obtain ⟨z, hz⟩ := hE
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let e : Rn d := Pi.single i (1 : ℝ)
  let line (s : ℝ) := z + s • e
  let J := Ioo (0 : ℝ) r
  have hJ : DefinableSetOf S.Definable J := S.definableIoo 0 r
  have hNorm : ‖e‖ = 1 := by
    change ‖(Pi.single i (1 : ℝ) : Rn d)‖ = 1
    rw [Pi.norm_single, norm_one]
  refine ⟨r, hr, line, ?_, ?_, ?_⟩
  · apply OMinStructure.definableMap_of_coordinateRn hJ
    intro j
    change S.DefinableMap J (fun s => z j + s * e j)
    simpa only [add_comm, mul_comm] using
      S.definable_restrict (subset_univ J) hJ (S.definableRealAffine (e j) (z j))
  · intro s hs
    apply hBall.trans interior_subset
    have hDist : dist (line s) z = s := by
      simp [line, dist_eq_norm, norm_smul, hNorm, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
    rw [Metric.mem_ball, hDist]
    exact hs.2
  · intro s
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add z

end LeanOMIN.OMinStructure
