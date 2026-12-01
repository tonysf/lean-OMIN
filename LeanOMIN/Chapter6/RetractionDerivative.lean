import LeanOMIN.Chapter6.IntrinsicGradient
import LeanOMIN.Ominimal.Pairing
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Function Filter
open scoped Topology

namespace LeanOMIN

theorem hasFDerivAt_dotProduct_self {n : ℕ} (x : Rn n) :
    HasFDerivAt (fun v : Rn n => dotProduct v v) (coordinateLinearMap ((2 : ℝ) • x)) x := by
  let e (i : Fin n) : Rn n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h (i : Fin n) : HasFDerivAt (fun v : Rn n => v i * v i)
      (x i • e i + x i • e i) x := (e i).hasFDerivAt.mul (e i).hasFDerivAt
  have hSum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun i _ => h i)
  refine hSum.congr_fderiv ?_
  ext w
  rw [coordinateLinearMap_eq_dotProduct, smul_dotProduct]
  simp only [e, dotProduct, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, two_mul,
    Finset.sum_add_distrib]

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- At a carrier point, a differentiable retraction along the normal bundle
has differential equal to the Euclidean tangent projection. -/
theorem hasFDerivAt_normalRetraction_eq_tangentProjection (T : SmoothCellChart S k d A)
    (hk : 0 < k) {x : Rn n} (hx : x ∈ A)
    {p : Rn n → Rn n} {P : Rn n →L[ℝ] Rn n} (hpx : p x = x) (hDiff : HasFDerivAt p P x)
    (hLocal : ∀ᶠ y in 𝓝 x, (p y, y - p y) ∈ T.normalBundle) (v : Rn n) :
    P v = T.tangentProjection x v := by
  have hTan : P v ∈ T.tangentSpace x := by
    have h := T.hasFDerivAt_mem_tangentSpace hk hDiff (hLocal.mono fun _ hy => hy.1) v
    rwa [hpx] at h
  apply T.eq_tangentProjection_of_isTangentProjection hk hx
  refine ⟨hTan, hx, ?_⟩
  rintro _ ⟨w, rfl⟩
  let η (t : ℝ) := x + t • v
  have hη₀ : η 0 = x := by simp [η]
  have hη : HasDerivAt η v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hpη : HasDerivAt (p ∘ η) (P v) 0 :=
    hDiff.comp_hasDerivAt_of_eq 0 hη hη₀.symm
  let R (t : ℝ) := η t - p (η t)
  have hR : HasDerivAt R (v - P v) 0 := hη.sub hpη
  have hR₀ : R 0 = 0 := by simp only [R, hη₀, hpx, sub_self]
  have hRL : Tendsto (fun t => t⁻¹ • R t) (𝓝[≠] (0 : ℝ)) (𝓝 (v - P v)) := by
    simpa only [zero_add, hR₀, sub_zero] using hR.tendsto_slope_zero
  let τ (t : ℝ) := fderiv ℝ T.param (T.coord (p (η t))) w
  have hk' : (0 : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by
    exact_mod_cast hk
  have hD := (T.contDiffOn_param.fderiv_of_isOpen T.isOpen_domain hk').continuousOn
  have hDAt : ContinuousAt (fun z => fderiv ℝ T.param z) (T.coord x) :=
    hD.continuousAt (T.isOpen_domain.mem_nhds (T.coord_mapsTo hx))
  have hApply : ContinuousAt (fun z => fderiv ℝ T.param z w) (T.coord x) :=
    hDAt.clm_apply continuousAt_const
  have hCoord : ContinuousAt (fun t => T.coord (p (η t))) (0 : ℝ) :=
    T.contDiff_coord.continuous.continuousAt.comp hpη.continuousAt
  have hCoord₀ : T.coord (p (η 0)) = T.coord x := by rw [hη₀, hpx]
  have hApply₀ : ContinuousAt (fun z => fderiv ℝ T.param z w) (T.coord (p (η 0))) := by
    rw [hCoord₀]
    exact hApply
  have hτ : ContinuousAt τ 0 := by
    have h := hApply₀.tendsto.comp hCoord.tendsto
    exact h
  have hτL : Tendsto τ (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ T.param (T.coord x) w)) := by
    have hτ₀ : τ 0 = fderiv ℝ T.param (T.coord x) w := by simp only [τ, hCoord₀]
    rw [← hτ₀]
    exact hτ.tendsto.mono_left nhdsWithin_le_nhds
  have hηL : Tendsto η (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← hη₀]
    exact hη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hNormal : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (p (η t), R t) ∈ T.normalBundle := hηL.eventually hLocal
  have hPairZero : (fun t => dotProduct (t⁻¹ • R t) (τ t)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hNormal] with t ht
    have hMem : τ t ∈ T.tangentSpace (p (η t)) := ⟨w, rfl⟩
    rw [smul_dotProduct, ht.2 (τ t) hMem, smul_zero]
  have hPairL : Tendsto (fun t => dotProduct (t⁻¹ • R t) (τ t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (dotProduct (v - P v) (fderiv ℝ T.param (T.coord x) w))) :=
    (continuous_dotProduct_rn n).continuousAt.tendsto.comp (hRL.prodMk_nhds hτL)
  exact tendsto_nhds_unique hPairL (tendsto_const_nhds.congr' hPairZero.symm)

/-- Derivative formula for a smooth normal retraction on an ambient open
neighborhood of the carrier. -/
theorem fderiv_normalRetraction_eq_tangentProjection (T : SmoothCellChart S k d A)
    (hk : 0 < k) {Ω : Set (Rn n)} (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω)
    {p : Rn n → Rn n} (hp : ContDiffOn ℝ 1 p Ω) (hId : EqOn p id A)
    (hNormal : ∀ y ∈ Ω, (p y, y - p y) ∈ T.normalBundle) :
    ∀ x ∈ A, ∀ v, fderiv ℝ p x v = T.tangentProjection x v := by
  intro x hx v
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds (hAΩ hx)
  exact T.hasFDerivAt_normalRetraction_eq_tangentProjection hk hx (hId hx)
    ((hp.contDiffAt hNear).differentiableAt_one.hasFDerivAt) (hNear.mono fun y hy => hNormal y hy) v

/-- Squared normal displacement has ambient gradient twice the displacement. -/
theorem hasFDerivAt_squaredNormalDisplacement (T : SmoothCellChart S k d A) (hk : 0 < k)
    {p : Rn n → Rn n} {P : Rn n →L[ℝ] Rn n} {x : Rn n} (hp : HasFDerivAt p P x)
    (hLocal : ∀ᶠ y in 𝓝 x, (p y, y - p y) ∈ T.normalBundle) :
    HasFDerivAt (fun y => dotProduct (y - p y) (y - p y))
      (coordinateLinearMap ((2 : ℝ) • (x - p x))) x := by
  have hR : HasFDerivAt (fun y => y - p y) (ContinuousLinearMap.id ℝ (Rn n) - P) x :=
    (hasFDerivAt_id x).sub hp
  have h := (hasFDerivAt_dotProduct_self (x - p x)).comp x hR
  refine h.congr_fderiv ?_
  ext v
  have hTan := T.hasFDerivAt_mem_tangentSpace hk hp (hLocal.mono fun _ hy => hy.1) v
  have hPair := hLocal.self_of_nhds.2 (P v) hTan
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    coordinateLinearMap_eq_dotProduct, smul_dotProduct, dotProduct_sub, hPair, sub_zero, smul_zero]

/-- A `C^r` normal retraction has `C^(r+1)` squared displacement on the same open set. -/
theorem contDiffOn_squaredNormalDisplacement (T : SmoothCellChart S k d A) (hk : 0 < k)
    {r : ℕ} (hr : 0 < r) {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    {p : Rn n → Rn n} (hp : ContDiffOn ℝ r p Ω)
    (hNormal : ∀ x ∈ Ω, (p x, x - p x) ∈ T.normalBundle) :
    ContDiffOn ℝ (r + 1 : ℕ) (fun x => dotProduct (x - p x) (x - p x)) Ω := by
  let ρ (x : Rn n) := dotProduct (x - p x) (x - p x)
  let v (x : Rn n) := (2 : ℝ) • (x - p x)
  have hD (x : Rn n) (hx : x ∈ Ω) : HasFDerivAt ρ (coordinateLinearMap (v x)) x := by
    have hr' : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hr
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
    exact T.hasFDerivAt_squaredNormalDisplacement hk
      ((hp.contDiffAt hNear).differentiableAt hr').hasFDerivAt (hNear.mono fun y hy => hNormal y hy)
  have hTwo : ContDiffOn ℝ r (fun _ : Rn n => (2 : ℝ)) Ω := contDiffOn_const
  have hV : ContDiffOn ℝ r v Ω := hTwo.smul (contDiffOn_id.sub hp)
  have hL : ContDiffOn ℝ r (fun x => coordinateLinearMap (v x)) Ω := by
    apply contDiffOn_clm_apply.mpr
    intro w
    simp only [coordinateLinearMap_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (contDiffOn_pi.mp hV i)
  change ContDiffOn ℝ ((r : WithTop ℕ∞) + 1) ρ Ω
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mpr
    ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp,
      hL.congr (fun x hx => (hD x hx).fderiv)⟩

end SmoothCellChart

end LeanOMIN
