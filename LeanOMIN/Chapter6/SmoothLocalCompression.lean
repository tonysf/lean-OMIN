import LeanOMIN.Chapter6.DefinableEuclideanDistance
import LeanOMIN.Chapter6.SmoothCutoff

open Set Function Filter
open scoped Topology

namespace LeanOMIN.OMinStructure

/-- Every open neighborhood contains the range of a globally definable
smooth map that agrees locally with the identity at its center. -/
theorem exists_definable_smooth_map_into_open_eq_id_near (S : OMinStructure) (k : ℕ)
    {n : ℕ} {U : Set (Rn n)} (hU : IsOpen U) {x : Rn n} (hx : x ∈ U) :
    ∃ g : Rn n → Rn n, S.DefinableMap univ g ∧ ContDiff ℝ k g ∧ MapsTo g univ U ∧
      g =ᶠ[𝓝 x] id := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  let ρ := r ^ 2 / 4
  have hρ : 0 < ρ := div_pos (pow_pos hr _) (by norm_num)
  let Q (y : Rn n) := squaredEuclideanDistance y x
  let u (y : Rn n) := Q y / ρ - 1
  let b (y : Rn n) := 1 - smoothStep k (u y)
  let g (y : Rn n) := x + b y • (y - x)
  have hId : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hDefD : DefinableSetOf S.Definable (univ : Set (Rn n)) := S.definable_univ
  have hConst := S.definable_const (univ : Set (Rn n)) x hDefD
  have hQDef : S.DefinableMap univ Q := definableMap_squaredEuclideanDistance hDefD hId hConst
  have hQ : ContDiff ℝ k Q := (contDiff_dotProduct_self k).comp (contDiff_id.sub contDiff_const)
  have h1 := S.definable_const (univ : Set (Rn n)) (1 : ℝ) hDefD
  have huDef : S.DefinableMap univ u :=
    definableMap_sub (definableMap_div hQDef (S.definable_const _ ρ hDefD) (fun _ _ => hρ.ne')) h1
  have hbDef : S.DefinableMap univ b :=
    definableMap_sub h1 (S.definable_comp huDef (S.definableMap_smoothStep k) (mapsTo_univ _ _))
  have hb : ContDiff ℝ k b :=
    contDiff_const.sub ((contDiff_smoothStep k).comp ((hQ.div_const ρ).sub contDiff_const))
  have hg : ContDiff ℝ k g := contDiff_const.add (hb.smul (contDiff_id.sub contDiff_const))
  refine ⟨g, ?_, hg, ?_, ?_⟩
  · apply definableMap_of_coordinateRn hDefD
    intro i
    have hxi := S.definableMap_coordinate hConst i
    have hyi := S.definableMap_coordinate hId i
    exact definableMap_add hxi (definableMap_mul hbDef (definableMap_sub hyi hxi))
  · intro y _
    apply hBall
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + b y • (y - x) - x‖ < r
    have hbBounds : 0 ≤ b y ∧ b y ≤ 1 :=
      ⟨sub_nonneg.mpr (smoothStep_le_one k _), sub_le_self _ (smoothStep_nonneg k _)⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hbBounds.1]
    by_cases hLarge : 2 * ρ ≤ Q y
    · have hQuot : 2 ≤ Q y / ρ := (le_div_iff₀ hρ).mpr hLarge
      have hu : 1 ≤ u y := by change 1 ≤ Q y / ρ - 1; linarith
      rw [show b y = 0 by simp only [b, smoothStep_eq_one k hu, sub_self], zero_mul]
      exact hr
    · have hρr : 2 * ρ < r ^ 2 := by dsimp [ρ]; nlinarith [pow_pos hr 2]
      have hNorm : ‖y - x‖ < r := (sq_lt_sq₀ (norm_nonneg _) hr.le).mp <|
        (norm_sq_le_dotProduct_self (y - x)).trans_lt ((lt_of_not_ge hLarge).trans hρr)
      exact (mul_le_of_le_one_left (norm_nonneg _) hbBounds.2).trans_lt hNorm
  · have hxQ : Q x = 0 := by simp only [Q, squaredEuclideanDistance, sub_self, zero_dotProduct]
    have hxNear : Q x < ρ := by rw [hxQ]; exact hρ
    have hNear : ∀ᶠ y in 𝓝 x, Q y < ρ :=
      (isOpen_lt hQ.continuous continuous_const).mem_nhds hxNear
    filter_upwards [hNear] with y hy
    have hyQ : Q y / ρ ≤ 1 := (div_le_one hρ).mpr hy.le
    have hu : u y ≤ 0 := by change Q y / ρ - 1 ≤ 0; linarith
    have he : smoothStep k (u y) = 0 := (smoothStep_eq_zero_iff k _).mpr hu
    simp only [g, b, he, sub_zero, one_smul, add_sub_cancel, id_eq]

end LeanOMIN.OMinStructure
