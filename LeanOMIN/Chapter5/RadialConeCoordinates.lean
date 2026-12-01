import LeanOMIN.Chapter4.LocalConicEuclidean

open Set Function

namespace LeanOMIN

/-- The nonvertex part of a cone on a Euclidean sphere is a product of the
base with its positive radius coordinate. -/
theorem OMinStructure.exists_radialConeCoordinates (S : OMinStructure) {n : ℕ} {a : Rn n}
    {B : Set (Rn n)} (hB : S.Definable B) {r : ℝ} (hr : 0 < r)
    (hRadius : ∀ x ∈ B, euclideanRadius a x = r) :
    let D := Ioc 0 r ×ˢ B
    let C := coneOver a B \ {a}
    ∃ e : DefinableHomeomorph S D C,
      (∀ p ∈ D, euclideanRadius a (e.forward p) = p.1) ∧ ∀ x ∈ B, e.forward (r, x) = x := by
  let D := Ioc 0 r ×ˢ B
  let C := coneOver a B \ {a}
  let f := euclideanRadius a
  let ρ (p : ℝ × Rn n) := conePoint a (p.1 / r) p.2
  let ψ (x : Rn n) := (f x, conePoint a (r / f x) x)
  have hR (p : ℝ × Rn n) (hp : p ∈ D) : f (ρ p) = p.1 := by
    change euclideanRadius a (conePoint a (p.1 / r) p.2) = p.1
    rw [euclideanRadius_conePoint a p.2 (div_nonneg hp.1.1.le hr.le),
      hRadius _ hp.2, div_mul_cancel₀ _ hr.ne']
  have hImage : ρ '' D = C := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have ht : p.1 / r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hp.1.1.le hr.le, (div_le_one hr).mpr hp.1.2⟩
      refine ⟨⟨(p.1 / r, p.2), ⟨ht, hp.2⟩, rfl⟩, ?_⟩
      intro h
      have he : ρ p = a := mem_singleton_iff.mp h
      exact hp.1.1.ne' ((hR p hp).symm.trans (he ▸ euclideanRadius_self a))
    · rintro ⟨⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩, hNe⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      have hs0 : s ≠ 0 := by
        intro he
        apply hNe
        change conePoint a s x ∈ {a}
        simp [he]
      have hsPos := hs'.1.lt_of_ne hs0.symm
      have hMul : s * r ∈ Ioc (0 : ℝ) r :=
        ⟨mul_pos hsPos hr, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs'.2 hr.le⟩
      refine ⟨(s * r, x), ⟨hMul, hx⟩, ?_⟩
      change conePoint a (s * r / r) x = conePoint a s x
      rw [mul_div_cancel_right₀ _ hr.ne']
  have hLeft (p : ℝ × Rn n) (hp : p ∈ D) : ψ (ρ p) = p := by
    refine Prod.ext (hR p hp) ?_
    change conePoint a (r / f (ρ p)) (conePoint a (p.1 / r) p.2) = p.2
    rw [hR p hp, ← conePoint_mul]
    have he : r / p.1 * (p.1 / r) = 1 := by field_simp [hr.ne', hp.1.1.ne']
    rw [he, conePoint_one]
  have hDiv (x : Rn n) (hx : x ∈ C) : f x ≠ 0 := fun h =>
    hx.2 (mem_singleton_iff.mpr (euclideanRadius_eq_zero_iff.mp h))
  have hJ : DefinableSetOf S.Definable (Ioc (0 : ℝ) r) := by
    have hZero : DefinableSetOf S.Definable ({0} : Set ℝ) := by simpa only [Icc_self] using S.definableIcc 0 0
    rw [← Icc_diff_left, diff_eq]
    exact S.definable_inter (S.definableIcc 0 r) (S.definable_compl hZero)
  have hDdef : DefinableSetOf S.Definable D := S.definable_prod hJ hB
  have ht := S.definable_restrict (subset_univ D) hDdef (S.definableMap_prod_fst ℝ (Rn n))
  have hx := S.definable_restrict (subset_univ D) hDdef (S.definableMap_prod_snd ℝ (Rn n))
  have hρ : S.DefinableMap D ρ := S.definableMap_conePoint a hDdef
    (OMinStructure.definableMap_div ht (S.definable_const D r hDdef) (fun _ _ => hr.ne')) hx
  have hCdef : S.Definable C := hImage ▸ S.definable_image hρ
  have hCf : S.DefinableMap C f := S.definable_restrict (subset_univ C) hCdef (S.definable_euclideanRadius a)
  have hCdef' : DefinableSetOf S.Definable C := hCdef
  have hId : S.DefinableMap C (id : Rn n → Rn n) := S.definableMap_coordinateEmbedding (Embedding.refl _) hCdef
  have hψ : S.DefinableMap C ψ := S.definableMap_prodMk hCf
    (S.definableMap_conePoint a hCdef' (OMinStructure.definableMap_div (S.definable_const C r hCdef') hCf hDiv) hId)
  have hρc : Continuous ρ :=
    (continuous_conePoint a).comp ((continuous_fst.div_const r).prodMk continuous_snd)
  have hfc : ContinuousOn f C := (continuous_euclideanRadius a).continuousOn
  have hRatio : ContinuousOn (fun x => r / f x) C := continuousOn_const.div hfc hDiv
  have hψc : ContinuousOn ψ C :=
    hfc.prodMk ((continuous_conePoint a).comp_continuousOn (hRatio.prodMk continuousOn_id))
  have hMaps : MapsTo ρ D C := fun _ hp => hImage ▸ mem_image_of_mem ρ hp
  have hMaps' : MapsTo ψ C D := by
    intro x hx
    rw [← hImage] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [hLeft p hp]
    exact hp
  have hRight : RightInvOn ψ ρ C := by
    intro x hx
    rw [← hImage] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [hLeft p hp]
  let e : DefinableHomeomorph S D C := ⟨ρ, ψ, hMaps, hMaps', ⟨hLeft, hRight⟩, hρ, hψ, hρc.continuousOn, hψc⟩
  refine ⟨e, hR, ?_⟩
  intro x hx
  change conePoint a (r / r) x = x
  rw [div_self hr.ne', conePoint_one]

end LeanOMIN
