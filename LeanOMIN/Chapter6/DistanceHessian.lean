import LeanOMIN.Chapter6.DefinableEuclideanDistance

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace SmoothCellChart

/-- Orthogonal projection fixes precisely the tangent vectors. -/
theorem tangentProjection_eq_self_iff {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (T : SmoothCellChart S k d A) (hk : 0 < k) {x : Rn n} (hx : x ∈ A) (v : Rn n) :
    T.tangentProjection x v = v ↔ v ∈ T.tangentSpace x := by
  constructor
  · intro h
    rw [← h]
    exact T.tangentProjection_mem_tangentSpace hk hx v
  · intro hv
    exact (T.eq_tangentProjection_of_isTangentProjection hk hx
      ⟨hv, hx, fun w _ => by simp⟩).symm

end SmoothCellChart

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A Ω : Set (Rn n)}
  {p : Rn n → Rn n}

/-- At a manifold point the derivative of a differentiable Euclidean
nearest-point projection is orthogonal projection onto the tangent space. -/
theorem fderiv_nearestPointProjection_eq_tangentProjection
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω) (hp : DifferentiableOn ℝ p Ω)
    (hMap : MapsTo p Ω A) (hId : EqOn p id A)
    (hMin : ∀ y ∈ Ω, IsMinOn (squaredEuclideanDistance y) (closure A) (p y))
    {U : Set (Rn n)} (hU : IsOpen U) (T : SmoothCellChart S k d (A ∩ U))
    {x : Rn n} (hx : x ∈ A ∩ U) (v : Rn n) :
    fderiv ℝ p x v = T.tangentProjection x v := by
  have hxΩ : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds (hAΩ hx.1)
  have hDiff := (hp x (hAΩ hx.1)).differentiableAt hxΩ
  have hPx : p x = x := hId hx.1
  have hpU : p x ∈ U := hPx.symm ▸ hx.2
  have hNear : ∀ᶠ y in 𝓝 x, p y ∈ U := hDiff.continuousAt.tendsto.eventually (hU.mem_nhds hpU)
  have hNormal : ∀ᶠ y in 𝓝 x, (p y, y - p y) ∈ T.normalBundle := by
    filter_upwards [hxΩ, hNear] with y hyΩ hyU
    rw [← T.manifoldNormalBundle_inter_eq hk hU]
    refine ⟨hM.mem_normalBundle_of_isMinOn_squaredEuclideanDistance hk (hMap hyΩ) ?_, hyU, mem_univ _⟩
    exact fun q hq => hMin y hyΩ (subset_closure hq)
  exact T.hasFDerivAt_normalRetraction_eq_tangentProjection hk hx hPx hDiff.hasFDerivAt hNormal v

private theorem coordinateGradient_euclideanDistanceTo_sq
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) (hΩ : IsOpen Ω)
    (hp : DifferentiableOn ℝ p Ω) (hMap : MapsTo p Ω A)
    (hMin : ∀ y ∈ Ω, IsMinOn (squaredEuclideanDistance y) (closure A) (p y))
    {x : Rn n} (hx : x ∈ Ω) :
    coordinateGradient (fun y => euclideanDistanceTo A y ^ 2) x = (2 : ℝ) • (x - p x) := by
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
  have hDiff := ((hp x hx).differentiableAt hNear).hasFDerivAt
  have hProx : ∀ᶠ y in 𝓝 x, p y ∈ A ∧ IsMinOn (squaredEuclideanDistance y) A (p y) :=
    hNear.mono fun y hy => ⟨hMap hy, fun _ hq => hMin y hy (subset_closure hq)⟩
  have hE : (fun y => euclideanDistanceTo A y ^ 2) =ᶠ[𝓝 x]
      fun y => squaredEuclideanDistance y (p y) := by
    filter_upwards [hNear] with y hy
    rw [← euclideanDistanceTo_closure]
    exact euclideanDistanceTo_sq_eq_of_isMinOn (subset_closure (hMap hy)) (hMin y hy)
  have hDeriv := (hM.hasFDerivAt_squaredEuclideanDistance_projection hk hDiff hProx).congr_of_eventuallyEq hE
  funext i
  rw [coordinateGradient, hDeriv.fderiv, coordinateLinearMap_single]

/-- The Hessian of squared Euclidean distance at a manifold point is
twice orthogonal projection onto the normal space. -/
theorem fderiv_coordinateGradient_euclideanDistanceTo_sq_at_carrier
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω) (hp : DifferentiableOn ℝ p Ω)
    (hMap : MapsTo p Ω A) (hId : EqOn p id A)
    (hMin : ∀ y ∈ Ω, IsMinOn (squaredEuclideanDistance y) (closure A) (p y))
    {U : Set (Rn n)} (hU : IsOpen U) (T : SmoothCellChart S k d (A ∩ U))
    {x : Rn n} (hx : x ∈ A ∩ U) (v : Rn n) :
    fderiv ℝ (coordinateGradient (fun y => euclideanDistanceTo A y ^ 2)) x v =
      (2 : ℝ) • (v - T.tangentProjection x v) := by
  have hxΩ : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds (hAΩ hx.1)
  have hP := ((hp x (hAΩ hx.1)).differentiableAt hxΩ).hasFDerivAt
  have hD := ((hasFDerivAt_id x).sub hP).const_smul (2 : ℝ)
  have hGrad : HasFDerivAt (coordinateGradient (fun y => euclideanDistanceTo A y ^ 2))
      ((2 : ℝ) • (ContinuousLinearMap.id ℝ (Rn n) - fderiv ℝ p x)) x :=
    hD.congr_of_eventuallyEq
      (hxΩ.mono fun _ hy => hM.coordinateGradient_euclideanDistanceTo_sq hk hΩ hp hMap hMin hy)
  rw [hGrad.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  rw [hM.fderiv_nearestPointProjection_eq_tangentProjection hk hΩ hAΩ hp hMap hId hMin hU T hx]

/-- The kernel of the Hessian of squared Euclidean distance at a manifold
point is exactly its tangent space. -/
theorem fderiv_coordinateGradient_euclideanDistanceTo_sq_eq_zero_iff
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω) (hp : DifferentiableOn ℝ p Ω)
    (hMap : MapsTo p Ω A) (hId : EqOn p id A)
    (hMin : ∀ y ∈ Ω, IsMinOn (squaredEuclideanDistance y) (closure A) (p y))
    {U : Set (Rn n)} (hU : IsOpen U) (T : SmoothCellChart S k d (A ∩ U))
    {x : Rn n} (hx : x ∈ A ∩ U) (v : Rn n) :
    fderiv ℝ (coordinateGradient (fun y => euclideanDistanceTo A y ^ 2)) x v = 0 ↔
      v ∈ T.tangentSpace x := by
  rw [hM.fderiv_coordinateGradient_euclideanDistanceTo_sq_at_carrier hk hΩ hAΩ hp hMap hId hMin hU T hx,
    smul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_eq_zero, eq_comm,
    T.tangentProjection_eq_self_iff hk hx]

end IsDefinableSmoothManifold

end LeanOMIN
