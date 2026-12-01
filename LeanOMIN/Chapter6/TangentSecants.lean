import LeanOMIN.Chapter6.CellTangents
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Function Filter Asymptotics
open scoped Topology

namespace LeanOMIN

/-- The scaled secants of a set. Coincident endpoints include the zero
vectors over isolated points. -/
def scaledSecants {n : ℕ} (A : Set (Rn n)) : Set ((Rn n × Rn n) × Rn n) :=
  {p | p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ ∃ c : ℝ, p.2 = c • (p.1.1 - p.1.2)}

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

private theorem mem_tangentSpace_of_mem_closure_scaledSecants (T : SmoothCellChart S k d A)
    (hk : 0 < k) {x v : Rn n} (hx : x ∈ A)
    (hv : ((x, x), v) ∈ closure (scaledSecants A)) : v ∈ T.tangentSpace x := by
  obtain ⟨p, hp, hpLim⟩ := mem_closure_iff_seq_limit.mp hv
  choose c hc using fun j => (hp j).2.2
  let x₁ (j : ℕ) := (p j).1.1
  let x₂ (j : ℕ) := (p j).1.2
  let z := T.coord x
  let D := fderiv ℝ T.param z
  let z₁ (j : ℕ) := T.coord (x₁ j)
  let z₂ (j : ℕ) := T.coord (x₂ j)
  have hp₁ : Tendsto x₁ atTop (𝓝 x) := hpLim.fst_nhds.fst_nhds
  have hp₂ : Tendsto x₂ atTop (𝓝 x) := hpLim.fst_nhds.snd_nhds
  have hz₁ : Tendsto z₁ atTop (𝓝 z) := T.coordLinearMap.continuous.continuousAt.tendsto.comp hp₁
  have hz₂ : Tendsto z₂ atTop (𝓝 z) := T.coordLinearMap.continuous.continuousAt.tendsto.comp hp₂
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk)
  have hD : HasStrictFDerivAt T.param D z :=
    (T.contDiffOn_param.contDiffAt (T.isOpen_domain.mem_nhds (T.coord_mapsTo hx))).hasStrictFDerivAt hk'
  let Δ (j : ℕ) := z₁ j - z₂ j
  let err (j : ℕ) := T.param (z₁ j) - T.param (z₂ j) - D (Δ j)
  have hErr : err =o[atTop] Δ := hD.isLittleO.comp_tendsto (hz₁.prodMk_nhds hz₂)
  have hScaled := (isBigO_refl c atTop).smul_isLittleO hErr
  have hScaleCoord (j : ℕ) : c j • Δ j = T.coordLinearMap (p j).2 := by
    change c j • (T.coordLinearMap (x₁ j) - T.coordLinearMap (x₂ j)) = _
    rw [hc j, map_smul, map_sub]
  have hΔLim : Tendsto (fun j => c j • Δ j) atTop (𝓝 (T.coordLinearMap v)) := by
    simp_rw [hScaleCoord]
    exact T.coordLinearMap.continuous.continuousAt.tendsto.comp hpLim.snd_nhds
  have hErrLim : Tendsto (fun j => c j • err j) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hScaled.trans_isBigO (hΔLim.isBigO_one ℝ))
  have hSplitErr (j : ℕ) : c j • err j = (p j).2 - D (c j • Δ j) := by
    change c j • (T.param (T.coord (x₁ j)) - T.param (T.coord (x₂ j)) - D (Δ j)) = _
    rw [T.rightInvOn_coord (hp j).1, T.rightInvOn_coord (hp j).2.1, smul_sub, ← map_smul, ← hc j]
  have hvLim : Tendsto (fun j => c j • err j) atTop (𝓝 (v - D (T.coordLinearMap v))) := by
    simp_rw [hSplitErr]
    exact hpLim.snd_nhds.sub (D.continuous.continuousAt.tendsto.comp hΔLim)
  exact ⟨T.coord v, (sub_eq_zero.mp (tendsto_nhds_unique hvLim hErrLim)).symm⟩

private theorem mem_closure_scaledSecants_of_mem_tangentSpace (T : SmoothCellChart S k d A)
    (hk : 0 < k) {x v : Rn n} (hx : x ∈ A)
    (hv : v ∈ T.tangentSpace x) : ((x, x), v) ∈ closure (scaledSecants A) := by
  obtain ⟨u, rfl⟩ := hv
  let z := T.coord x
  let η (t : ℝ) := z + t • u
  let γ := T.param ∘ η
  have hη₀ : η 0 = z := by simp [η]
  have hγ₀ : γ 0 = x := congrArg T.param hη₀ |>.trans (T.rightInvOn_coord hx)
  have hη : HasDerivAt η u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hz : z ∈ T.domain := T.coord_mapsTo hx
  have hγ : HasDerivAt γ (fderiv ℝ T.param z u) 0 :=
    (T.hasFDerivAt_param hk hz).comp_hasDerivAt_of_eq 0 hη hη₀.symm
  have hηL : Tendsto η (𝓝[≠] (0 : ℝ)) (𝓝 z) := by
    rw [← hη₀]
    exact hη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hγL : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← hγ₀]
    exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSecLim : Tendsto (fun t => t⁻¹ • (γ t - x)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ T.param z u)) := by
    simpa only [zero_add, hγ₀] using hγ.tendsto_slope_zero
  have hNear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), η t ∈ T.domain :=
    hηL.eventually (T.isOpen_domain.mem_nhds hz)
  apply mem_closure_of_tendsto ((hγL.prodMk_nhds tendsto_const_nhds).prodMk_nhds hSecLim)
  exact hNear.mono fun t ht => ⟨T.bijOn_param.mapsTo ht, hx, t⁻¹, rfl⟩

/-- Coste 6.9. The tangent vectors at a point of a smooth chart are
exactly the limits of scaled secants whose endpoints both tend to that point. -/
theorem mem_tangentSpace_iff_mem_closure_scaledSecants (T : SmoothCellChart S k d A)
    (hk : 0 < k) {x v : Rn n} (hx : x ∈ A) :
    v ∈ T.tangentSpace x ↔ ((x, x), v) ∈ closure (scaledSecants A) :=
  ⟨T.mem_closure_scaledSecants_of_mem_tangentSpace hk hx, T.mem_tangentSpace_of_mem_closure_scaledSecants hk hx⟩

end SmoothCellChart

end LeanOMIN
