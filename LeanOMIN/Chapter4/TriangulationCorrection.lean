import LeanOMIN.Chapter4.RadialBodies

open Set Function

namespace LeanOMIN

/-- A preliminary chart of a closed cone cell can be corrected to agree
with an already constructed chart of its boundary, while preserving the
chosen linear projection. -/
theorem OMinStructure.exists_definable_coneCell_correction (S : OMinStructure)
    {m n : ℕ} (L : Rn n →ₗ[ℝ] Rn m)
    {a : Rn n} {B Q T : Set (Rn n)} {θ φ : Rn n → Rn n}
    (hB : S.Definable B) (hCompact : IsCompact B) (ha : a ∉ B)
    (hRays : HasUniqueRays a B)
    (hθ : S.DefinableMap (coneOver a B) θ) (hθc : ContinuousOn θ (coneOver a B))
    (hθbij : BijOn θ (coneOver a B) Q) (hθB : BijOn θ B T)
    (hφ : S.DefinableMap B φ) (hφc : ContinuousOn φ B) (hφbij : BijOn φ B T)
    (hProjθ : EqOn (L ∘ θ) L (coneOver a B)) (hProjφ : EqOn (L ∘ φ) L B) :
    ∃ Φ : Rn n → Rn n,
      S.DefinableMap (coneOver a B) Φ ∧ ContinuousOn Φ (coneOver a B) ∧
      BijOn Φ (coneOver a B) Q ∧ EqOn Φ φ B ∧ EqOn (L ∘ Φ) L (coneOver a B) := by
  let C := coneOver a B
  have hBC : B ⊆ C := fun x hx =>
    ⟨(1, x), ⟨⟨zero_le_one, le_rfl⟩, hx⟩, conePoint_one _ _⟩
  have hC : IsCompact C := (isCompact_Icc.prod hCompact).image (continuous_conePoint a)
  let ψ := invFunOn θ C
  have hψ : S.DefinableMap Q ψ := S.definableMap_invFunOn hθ hθbij
  have hψc : ContinuousOn ψ Q := continuousOn_invFunOn_of_compact_bijOn hC hθc hθbij
  have hTQ : T ⊆ Q := hθB.surjOn.trans ((image_mono hBC).trans hθbij.mapsTo.image_subset)
  have hBψ : BijOn ψ T B := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, he⟩ := hθB.surjOn hy
      have hInv : ψ y = x := he ▸ hθbij.injOn.leftInvOn_invFunOn (hBC hx)
      exact hInv.symm ▸ hx
    · intro y hy z hz he
      exact (hθbij.surjOn.rightInvOn_invFunOn (hTQ hy)).symm.trans
        ((congrArg θ he).trans (hθbij.surjOn.rightInvOn_invFunOn (hTQ hz)))
    · intro x hx
      exact ⟨θ x, hθB.mapsTo hx, hθbij.injOn.leftInvOn_invFunOn (hBC hx)⟩
  let ρ := ψ ∘ φ
  have hρ : S.DefinableMap B ρ := S.definable_comp hφ hψ (hφbij.mapsTo.mono_right hTQ)
  have hρc : ContinuousOn ρ B := hψc.comp hφc (hφbij.mapsTo.mono_right hTQ)
  have hρbij : BijOn ρ B B := hBψ.comp hφbij
  have hρProj : EqOn (L ∘ ρ) L B := by
    intro x hx
    have hψC := hBC (hρbij.mapsTo hx)
    have hInv : θ (ψ (φ x)) = φ x := hθbij.surjOn.rightInvOn_invFunOn (hTQ (hφbij.mapsTo hx))
    change L (ψ (φ x)) = L x
    calc
      _ = L (θ (ψ (φ x))) := (hProjθ hψC).symm
      _ = L (φ x) := congrArg L hInv
      _ = L x := hProjφ hx
  obtain ⟨η, hη, hηc, hηbij, hηρ, hRadial⟩ :=
    S.exists_definable_coneExtension hB hCompact ha hρ hρc hρbij hRays
  refine ⟨θ ∘ η, S.definable_comp hη hθ hηbij.mapsTo, hθc.comp hηc hηbij.mapsTo,
    hθbij.comp hηbij, ?_, ?_⟩
  · intro x hx
    change θ (η x) = φ x
    rw [hηρ hx]
    exact hθbij.surjOn.rightInvOn_invFunOn (hTQ (hφbij.mapsTo hx))
  · intro x hx
    calc
      L (θ (η x)) = L (η x) := hProjθ (hηbij.mapsTo hx)
      _ = L x := coneExtension_preserves_linearMap L hρProj hRadial hx

end LeanOMIN
