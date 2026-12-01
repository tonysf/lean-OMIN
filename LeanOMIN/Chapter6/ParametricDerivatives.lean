import LeanOMIN.Chapter6.ParametricLimits
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Topology

namespace LeanOMIN.OMinStructure

/-- In a definable family, the derivative relation in the real variable is
definable at a definable family of centers, relative to each fiber domain. -/
theorem definableHasDerivWithinAt_family (S : OMinStructure) {m : ℕ} {A : Set (Rn m × ℝ)}
    {f : Rn m × ℝ → ℝ} {center : Rn m → ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f)
    (hc : S.DefinableMap univ center) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | (p.1, center p.1) ∈ A ∧
      HasDerivWithinAt (fun t => f (p.1, t)) p.2 {t | (p.1, t) ∈ A} (center p.1)} := by
  let T := Rn m × ℝ
  let atCenter (p : T) := (p.1, center p.1)
  have hbase : S.DefinableMap (univ : Set T) Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have hpoint : S.DefinableMap (univ : Set T) Prod.snd := S.definableCoordinateEval (Fin.last m)
  have hcenter := S.definable_comp hbase hc (mapsTo_univ _ _)
  have hAtCenter : S.DefinableMap (univ : Set T) atCenter := S.definableMap_prodMk hbase hcenter
  let D := {p : T | atCenter p ∈ A ∧ p ∈ A ∧ p.2 ≠ center p.1}
  have hAtDom : DefinableSetOf S.Definable {p : T | atCenter p ∈ A} := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn hAtCenter hA
  have hNe : DefinableSetOf S.Definable {p : T | p.2 ≠ center p.1} := by
    have h := S.definable_eq_of_definableMaps hpoint hcenter
    simp only [mem_univ, true_and] at h
    exact S.definable_compl h
  have hD : DefinableSetOf S.Definable D := S.definable_inter hAtDom (S.definable_inter hA hNe)
  have hfc : S.DefinableMap D (fun p => f (atCenter p)) :=
    S.definable_comp (S.definable_restrict (subset_univ D) hD hAtCenter) hf (fun _ hp => hp.1)
  have hfp : S.DefinableMap D f := S.definable_restrict (fun _ hp => hp.2.1) hD hf
  have hDen : S.DefinableMap D (fun p => p.2 - center p.1) :=
    definableMap_sub (S.definable_restrict (subset_univ D) hD hpoint)
      (S.definable_restrict (subset_univ D) hD hcenter)
  let quotient (p : T) := (f p - f (atCenter p)) / (p.2 - center p.1)
  have hQuotient : S.DefinableMap D quotient :=
    definableMap_div (definableMap_sub hfp hfc) hDen (fun _ hp => sub_ne_zero.mpr hp.2.2)
  let G := {p : T | Tendsto (fun y => quotient (p.1, y)) (𝓝[{y | (p.1, y) ∈ D}] (center p.1)) (𝓝 p.2)}
  have hG : DefinableSetOf S.Definable G := S.definableParametricLimitGraph hc hD hQuotient
  have he : {p : T | (p.1, center p.1) ∈ A ∧
      HasDerivWithinAt (fun t => f (p.1, t)) p.2 {t | (p.1, t) ∈ A} (center p.1)} =
        {p : T | atCenter p ∈ A} ∩ G := by
    ext p
    change (atCenter p ∈ A ∧ HasDerivWithinAt (fun t => f (p.1, t)) p.2
      {t | (p.1, t) ∈ A} (center p.1)) ↔ atCenter p ∈ A ∧ p ∈ G
    apply and_congr_right
    intro hp
    have hFiber : {t | (p.1, t) ∈ D} = {t | (p.1, t) ∈ A} \ {center p.1} := by
      ext t
      change (atCenter p ∈ A ∧ (p.1, t) ∈ A ∧ t ≠ center p.1) ↔ (p.1, t) ∈ A ∧ t ≠ center p.1
      simp [hp]
    rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field]
    change _ ↔ Tendsto (fun y => quotient (p.1, y)) (𝓝[{y | (p.1, y) ∈ D}] (center p.1)) (𝓝 p.2)
    rw [hFiber]
  rw [he]
  exact S.definable_inter hAtDom hG

/-- The derivative in the real variable of a definable family is definable
at centers whose fiber domain is a neighborhood. -/
theorem definableHasDerivAt_family (S : OMinStructure) {m : ℕ} {A : Set (Rn m × ℝ)}
    {f : Rn m × ℝ → ℝ} {center : Rn m → ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f)
    (hc : S.DefinableMap univ center)
    (hOpen : ∀ x, (x, center x) ∈ A → {t | (x, t) ∈ A} ∈ 𝓝 (center x)) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | (p.1, center p.1) ∈ A ∧
      HasDerivAt (fun t => f (p.1, t)) p.2 (center p.1)} := by
  convert S.definableHasDerivWithinAt_family hA hf hc using 1
  ext p
  apply and_congr_right
  intro hp
  exact ⟨HasDerivAt.hasDerivWithinAt, fun h => h.hasDerivAt (hOpen p.1 hp)⟩

end LeanOMIN.OMinStructure
