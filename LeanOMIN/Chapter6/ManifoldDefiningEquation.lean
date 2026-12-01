import LeanOMIN.Chapter6.DefinableEuclideanDistance
import LeanOMIN.Chapter6.SmoothCutoff

open Set Function Filter
open scoped Topology

namespace LeanOMIN.IsDefinableSmoothManifold

/-- Coste 6.16 for a locally charted manifold of order at least two.
The defining equation is bounded by one and is smooth to the same order
as the manifold off its missing boundary. -/
theorem exists_definable_smooth_defining_equation {S : OMinStructure} {k d n : ℕ}
    {A : Set (Rn n)} (hM : IsDefinableSmoothManifold S k d A) (hk : 1 < k) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧
      ContDiffOn ℝ k f (closure A \ A)ᶜ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = A := by
  rcases A.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty]
    exact ⟨fun _ => 1, S.definable_const _ 1 S.definable_univ, contDiffOn_const,
      fun _ => ⟨zero_le_one, le_rfl⟩, by simp⟩
  obtain ⟨Ω, hΩDef, hΩ, hAΩ, p, _, _, hMap, _, hMin, hSq, _, _⟩ :=
    hM.exists_definable_nearestPointProjection_with_smooth_distance hk
  obtain ⟨ψ, hψDef, hψCont, hψPos, hψZero⟩ :
      ∃ ψ : Rn n → ℝ, S.DefinableMap univ ψ ∧ Continuous ψ ∧
        (∀ x ∈ Ω, 0 < ψ x) ∧ ∀ x ∉ Ω, ψ x = 0 := by
    rcases Ωᶜ.eq_empty_or_nonempty with hEmpty | hNe
    · refine ⟨fun _ => 1, S.definable_const _ 1 S.definable_univ, continuous_const,
        fun _ _ => zero_lt_one, fun x hx => ?_⟩
      have h := show x ∈ Ωᶜ from hx
      rw [hEmpty] at h
      exact h.elim
    · refine ⟨euclideanDistanceTo Ωᶜ, S.definable_euclideanDistanceTo (S.definable_compl hΩDef),
        continuous_euclideanDistanceTo _, ?_, fun _ hx => euclideanDistanceTo_eq_zero_of_mem hx⟩
      intro x hx
      apply (euclideanDistanceTo_pos_iff_notMem_closure hNe x).mpr
      simpa only [hΩ.isClosed_compl.closure_eq, mem_compl_iff, not_not] using hx
  obtain ⟨E⟩ := S.exists_smoothExhaustion_of_isLocallyClosed k hΩDef hΩ.isLocallyClosed
  obtain ⟨e, heDef, heSmooth, heBounds⟩ := E.exists_positive_minorant_of_continuousOn
    (S.definable_restrict (subset_univ Ω) hΩDef hψDef) hψCont.continuousOn hψPos
  let g (x : Rn n) := euclideanDistanceTo A x ^ 2 / e x ^ 2
  let f := piecewiseOn Ω (smoothStep k ∘ g) (fun _ => 1)
  have heNe (x : Rn n) (hx : x ∈ Ω) : e x ^ 2 ≠ 0 := (pow_pos (heBounds x hx).1 _).ne'
  have hgSmooth : ContDiffOn ℝ k g Ω := hSq.div (heSmooth.pow 2) heNe
  have hDist := S.definable_restrict (subset_univ Ω) hΩDef
    (S.definable_euclideanDistanceTo hM.definable_carrier)
  have hgDef : S.DefinableMap Ω g := by
    simpa only [g, pow_two] using OMinStructure.definableMap_div
      (OMinStructure.definableMap_mul hDist hDist)
      (OMinStructure.definableMap_mul heDef heDef)
      (fun x hx => by simpa only [pow_two] using heNe x hx)
  have hfDef : S.DefinableMap univ f := by
    simpa only [union_compl_self] using S.definable_piecewise (A := Ω) (B := Ωᶜ)
      disjoint_compl_right hΩDef (S.definable_compl hΩDef)
      (S.definable_comp hgDef (S.definableMap_smoothStep k) (mapsTo_univ _ _))
      (S.definable_const Ωᶜ (1 : ℝ) (S.definable_compl hΩDef))
  have hfΩ : ContDiffOn ℝ k f Ω :=
    ((contDiff_smoothStep k).comp_contDiffOn hgSmooth).congr (fun _ hx => piecewiseOn_of_mem hx)
  have hAtOutside (x : Rn n) (hx : x ∈ (closure A \ A)ᶜ) (hxΩ : x ∉ Ω) :
      f =ᶠ[𝓝 x] fun _ => 1 := by
    have hxCl : x ∉ closure A := fun hc => hx ⟨hc, fun ha => hxΩ (hAΩ ha)⟩
    let c := euclideanDistanceTo A x / 2
    have hPos := (euclideanDistanceTo_pos_iff_notMem_closure hNe x).mpr hxCl
    have hc : 0 < c := half_pos hPos
    have hxBig : c < euclideanDistanceTo A x := by dsimp [c]; linarith
    have hNearBig := (isOpen_lt continuous_const (continuous_euclideanDistanceTo A)).mem_nhds hxBig
    have hxSmall : ψ x < c := (hψZero x hxΩ).symm ▸ hc
    have hNearSmall := (isOpen_lt hψCont continuous_const).mem_nhds hxSmall
    filter_upwards [hNearBig, hNearSmall] with y hyBig hySmall
    by_cases hyΩ : y ∈ Ω
    · rw [show f y = smoothStep k (g y) from piecewiseOn_of_mem hyΩ]
      apply smoothStep_eq_one
      have he := heBounds y hyΩ
      have hLt : e y < euclideanDistanceTo A y := (he.2.trans hySmall).trans hyBig
      apply (le_div_iff₀ (pow_pos he.1 2)).mpr
      rw [one_mul]
      exact (sq_le_sq₀ he.1.le (euclideanDistanceTo_nonnegative A y)).mpr hLt.le
    · exact piecewiseOn_of_not_mem hyΩ
  refine ⟨f, hfDef, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact (hfΩ.contDiffAt (hΩ.mem_nhds hxΩ)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hAtOutside x hx hxΩ)).contDiffWithinAt
  · intro x
    by_cases hx : x ∈ Ω
    · rw [show f x = smoothStep k (g x) from piecewiseOn_of_mem hx]
      exact ⟨smoothStep_nonneg k _, smoothStep_le_one k _⟩
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
  · ext x
    change f x = 0 ↔ x ∈ A
    by_cases hx : x ∈ Ω
    · rw [show f x = smoothStep k (g x) from piecewiseOn_of_mem hx, smoothStep_eq_zero_iff]
      constructor
      · intro h
        have hle : euclideanDistanceTo A x ^ 2 ≤ 0 := by
          simpa only [zero_mul] using (div_le_iff₀ (pow_pos (heBounds x hx).1 2)).mp h
        have hE := euclideanDistanceTo_sq_eq_of_isMinOn (subset_closure (hMap hx)) (hMin x hx).1
        rw [euclideanDistanceTo_closure] at hE
        have hQ : squaredEuclideanDistance x (p x) ≤ 0 := hE ▸ hle
        have hZero : dotProduct (x - p x) (x - p x) = 0 :=
          le_antisymm hQ (dotProduct_self_nonnegative _)
        have hxp := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hZero)
        simpa only [← hxp] using hMap hx
      · intro hxA
        simp only [g, euclideanDistanceTo_eq_zero_of_mem hxA, zero_pow (by decide : 2 ≠ 0),
          zero_div, le_rfl]
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨fun h => (one_ne_zero h).elim, fun h => (hx (hAΩ h)).elim⟩

/-- The defining equation of Coste 6.16 is available at order `k - 1`
for every positive manifold order, including order one. -/
theorem exists_definable_smooth_defining_equation_pred {S : OMinStructure} {k d n : ℕ}
    {A : Set (Rn n)} (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) :
    ∃ f : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) f ∧
      ContDiffOn ℝ (k - 1 : ℕ) f (closure A \ A)ᶜ ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = A := by
  by_cases hk' : 1 < k
  · obtain ⟨f, hf, hfs, hBounds, hZeros⟩ := hM.exists_definable_smooth_defining_equation hk'
    exact ⟨f, hf, hfs.of_le (by exact_mod_cast Nat.sub_le k 1), hBounds, hZeros⟩
  have hOrder : k - 1 = 0 := by omega
  rw [hOrder]
  let U := (closure A \ A)ᶜ
  have hCl := S.definableClosure hM.definable_carrier
  have hU : S.Definable U := S.definable_compl (S.definable_inter hCl (S.definable_compl hM.definable_carrier))
  obtain ⟨g, hg, hgCont, _, hBounds, hZeros⟩ :=
    S.exists_continuous_smooth_defining_equation 0 hCl isClosed_closure
  let f := piecewiseOn U g (fun _ => 1)
  have hf : S.DefinableMap univ f := by
    simpa only [union_compl_self] using S.definable_piecewise (A := U) (B := Uᶜ)
      disjoint_compl_right hU (S.definable_compl hU)
      (S.definable_restrict (subset_univ U) hU hg)
      (S.definable_const Uᶜ (1 : ℝ) (S.definable_compl hU))
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · exact contDiffOn_zero.mpr (hgCont.continuousOn.congr (fun _ hx => piecewiseOn_of_mem hx))
  · intro x
    by_cases hx : x ∈ U
    · rw [show f x = g x from piecewiseOn_of_mem hx]
      exact hBounds x
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨zero_le_one, le_rfl⟩
  · ext x
    change f x = 0 ↔ x ∈ A
    have hAU : A ⊆ U := fun _ hx h => h.2 hx
    by_cases hx : x ∈ U
    · rw [show f x = g x from piecewiseOn_of_mem hx]
      change x ∈ {y | g y = 0} ↔ x ∈ A
      rw [hZeros]
      exact ⟨fun hCl => by_contra fun hn => hx ⟨hCl, hn⟩, fun ha => subset_closure ha⟩
    · rw [show f x = 1 from piecewiseOn_of_not_mem hx]
      exact ⟨fun h => (one_ne_zero h).elim, fun h => (hx (hAU h)).elim⟩

end LeanOMIN.IsDefinableSmoothManifold
