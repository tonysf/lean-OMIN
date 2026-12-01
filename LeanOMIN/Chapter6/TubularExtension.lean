import LeanOMIN.Chapter6.ChartTubularNeighborhood
import LeanOMIN.Chapter6.RetractionDerivative

open Set Function Filter
open scoped Topology

namespace LeanOMIN.SmoothCellChart

/-- Extending an intrinsically smooth scalar map along a normal retraction
preserves its intrinsic gradient as the ordinary ambient gradient on the carrier. -/
theorem exists_definable_tubularExtension_with_intrinsicGradient
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)} (T : SmoothCellChart S k d A)
    (hk : 1 < k) {f : Rn n → ℝ} (hf : S.DefinableMap A f)
    (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain) :
    ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
      ∃ g : Rn n → ℝ, S.DefinableMap Ω g ∧ ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧
        EqOn g f A ∧ ∀ x ∈ A, coordinateGradient g x = T.intrinsicGradient f x := by
  have hkPos : 0 < k := by omega
  obtain ⟨Ω, hΩ, hOpen, hAΩ, p, hpDef, hpDiff, hpMap, hpId, hpNormal, _⟩ :=
    T.exists_definable_tubularRetraction hk
  let g := f ∘ p
  have hgDef : S.DefinableMap Ω g := S.definable_comp hpDef hf hpMap
  have hrk : ((k - 1 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.sub_le k 1
  have hCoord : ContDiffOn ℝ (k - 1 : ℕ) (T.coord ∘ p) Ω :=
    (T.contDiff_coord.of_le hrk).comp_contDiffOn hpDiff
  have hgDiff : ContDiffOn ℝ (k - 1 : ℕ) g Ω := by
    refine ((hs.of_le hrk).comp hCoord (T.coord_mapsTo.comp hpMap)).congr ?_
    intro x hx
    exact congrArg f (T.rightInvOn_coord (hpMap hx)).symm
  refine ⟨Ω, hΩ, hOpen, hAΩ, g, hgDef, hgDiff, fun x hx => congrArg f (hpId hx), ?_⟩
  intro x hx
  have hxΩ : x ∈ Ω := hAΩ hx
  have hr' : ((k - 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show k - 1 ≠ 0 by omega)
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hkPos
  have hpF := ((hpDiff.contDiffAt (hOpen.mem_nhds hxΩ)).differentiableAt hr').hasFDerivAt
  have hfChart := (hs.contDiffAt (T.isOpen_domain.mem_nhds (T.coord_mapsTo hx))).differentiableAt hk'
  have hpx : p x = x := hpId hx
  let v := T.intrinsicGradient f x
  have hRep : T.RepresentsDifferential f (p x) v := by
    rw [hpx]
    exact T.representsDifferential_intrinsicGradient hkPos hx hfChart
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hOpen.mem_nhds hxΩ
  have hNearNormal : ∀ᶠ y in 𝓝 x, (p y, y - p y) ∈ T.normalBundle :=
    hNear.mono fun y hy => hpNormal y hy
  have hpProj := T.hasFDerivAt_normalRetraction_eq_tangentProjection hkPos hx hpx hpF hNearNormal
  have hgF := hRep.hasFDerivAt_comp hkPos hpF (hNear.mono fun _ hy => hpMap hy)
  have hV : v ∈ T.tangentSpace x := T.intrinsicGradient_mem_tangentSpace hkPos hx
  have hL : (coordinateLinearMap v).comp (fderiv ℝ p x) = coordinateLinearMap v := by
    ext w
    rw [ContinuousLinearMap.comp_apply, coordinateLinearMap_eq_dotProduct, coordinateLinearMap_eq_dotProduct,
      hpProj, dotProduct_comm v (T.tangentProjection x w), T.dotProduct_tangentProjection hkPos hx w hV,
      dotProduct_comm w v]
  funext i
  change fderiv ℝ (f ∘ p) x (Pi.single i (1 : ℝ)) = v i
  rw [hgF.fderiv, hL, coordinateLinearMap_single]

end LeanOMIN.SmoothCellChart
