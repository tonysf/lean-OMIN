import LeanOMIN.Chapter4.LocalConicEuclidean
import LeanOMIN.Ominimal.LocalInfimum

/-!
# Local infima using Euclidean distance

The general sublevel-infimum argument also applies to the Euclidean balls
used in Coste, Exercise 1.16.
-/

open Set Filter Function
open scoped Topology

namespace LeanOMIN

/-- The infimum of values of `f` in Euclidean balls about `a`. -/
noncomputable def euclideanLocalInfimum {n : ℕ} (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) : ℝ → EReal :=
  radiusInfimum A f (euclideanRadius a)

private theorem euclidean_radius_basis {n : ℕ} (A : Set (Rn n)) (a : Rn n) :
    (𝓝[A] a).HasBasis (fun r : ℝ => 0 < r) (fun r => {x ∈ A | euclideanRadius a x < r}) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph
  have hFilter : Filter.comap e (𝓝[e '' A] (e a)) = 𝓝[A] a := by
    rw [nhdsWithin, nhdsWithin, Filter.comap_inf, Filter.comap_principal, e.injective.preimage_image,
      ← e.isInducing.nhds_eq_comap]
  have hBasis := (Metric.nhdsWithin_basis_ball (s := e '' A) (x := e a)).comap e
  rw [hFilter] at hBasis
  have he (r : ℝ) : e ⁻¹' (Metric.ball (e a) r ∩ e '' A) = {x ∈ A | euclideanRadius a x < r} := by
    ext x
    change (dist (e x) (e a) < r ∧ e x ∈ e '' A) ↔ x ∈ A ∧ euclideanRadius a x < r
    rw [e.injective.mem_set_image, and_comm]
    rfl
  simpa only [he] using hBasis

/-- The Euclidean local infima converge to the extended-real liminf. -/
theorem tendsto_euclideanLocalInfimum {n : ℕ} (A : Set (Rn n)) (f : Rn n → ℝ) (a : Rn n) :
    Tendsto (euclideanLocalInfimum A f a) (𝓝[>] (0 : ℝ)) (𝓝 ((𝓝[A] a).liminf (fun x => (f x : EReal)))) :=
  tendsto_radiusInfimum (euclidean_radius_basis A a)

namespace OMinStructure

variable (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ} {a : Rn n}

/-- The negative-infinity locus of Euclidean local infima is definable. -/
theorem definable_euclideanLocalInfimum_bot_locus (hf : S.DefinableMap A f) (ha : a ∈ closure A) :
    DefinableSetOf S.Definable {r : ℝ | 0 < r ∧ euclideanLocalInfimum A f a r = ⊥} :=
  S.definable_radiusInfimum_bot_locus hf (S.definable_euclideanRadius a)
    (fun _ hr => radiusValues_nonempty ha (continuous_euclideanRadius a).continuousAt (euclideanRadius_self a) hr)

/-- The finite-valued part of Euclidean local infima is definable. -/
theorem definable_euclideanLocalInfimum_toReal (hf : S.DefinableMap A f) (ha : a ∈ closure A) :
    S.DefinableMap {r : ℝ | 0 < r ∧ euclideanLocalInfimum A f a r ≠ ⊥}
      (fun r => (euclideanLocalInfimum A f a r).toReal) :=
  S.definable_radiusInfimum_toReal hf (S.definable_euclideanRadius a)
    (fun _ hr => radiusValues_nonempty ha (continuous_euclideanRadius a).continuousAt (euclideanRadius_self a) hr)

end OMinStructure

end LeanOMIN
