import LeanOMIN.Chapter6.TubularRadius
import LeanOMIN.Chapter6.SmoothMinorants
import LeanOMIN.Ominimal.Pairing
import Mathlib.Data.Real.Sqrt

open Set Function

namespace LeanOMIN

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- The normal tube with the usual Euclidean radius. Its defining inequality
uses the Euclidean squared length on the coordinate space. -/
def normalEuclideanTube (T : SmoothCellChart S k d A)
    (ε : Rn n → ℝ) : Set (Rn n × Rn n) :=
  T.normalSublevel (fun v => dotProduct v v) (fun x => ε x ^ 2)

theorem mem_normalEuclideanTube_iff (T : SmoothCellChart S k d A) {ε : Rn n → ℝ}
    {x v : Rn n} (hε : 0 ≤ ε x) :
    (x, v) ∈ T.normalEuclideanTube ε ↔ (x, v) ∈ T.normalBundle ∧ Real.sqrt (dotProduct v v) < ε x := by
  change ((x, v) ∈ T.normalBundle ∧ dotProduct v v < ε x ^ 2) ↔ _
  apply and_congr_right
  intro _
  have h := sq_lt_sq₀ (Real.sqrt_nonneg (dotProduct v v)) hε
  rwa [Real.sq_sqrt (dotProduct_self_nonnegative v)] at h

/-- A definable radius cuts a definable subset out of the normal bundle. -/
theorem definable_normalEuclideanTube (T : SmoothCellChart S k d A) (hk : 0 < k)
    {ε : Rn n → ℝ} (hε : S.DefinableMap A ε) :
    DefinableSetOf S.Definable (T.normalEuclideanTube ε) := by
  have hB := T.definable_normalBundle hk
  have hFirst : S.DefinableMap T.normalBundle Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hB
  have hSecond : S.DefinableMap T.normalBundle Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hB
  have hRadius := S.definable_comp hFirst hε (fun _ hp => hp.1)
  have hSq : S.DefinableMap T.normalBundle (fun p => ε p.1 ^ 2) := by
    simpa only [pow_two, comp_apply] using OMinStructure.definableMap_mul hRadius hRadius
  exact S.definable_lt_of_definableMaps (OMinStructure.definableMap_dotProduct hB hSecond hSecond) hSq

/-- A continuous radius gives an open subset in the normal bundle topology. -/
theorem isOpen_normalEuclideanTube (T : SmoothCellChart S k d A)
    {ε : Rn n → ℝ} (hε : ContinuousOn ε A) :
    IsOpen ((Subtype.val : T.normalBundle → Rn n × Rn n) ⁻¹' T.normalEuclideanTube ε) := by
  have hFirst : Continuous (fun p : T.normalBundle => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hSecond : Continuous (fun p : T.normalBundle => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hLen : Continuous (fun p : T.normalBundle => dotProduct p.val.2 p.val.2) :=
    (continuous_dotProduct_rn n).comp (hSecond.prodMk hSecond)
  have hRad : Continuous (fun p : T.normalBundle => ε p.val.1) :=
    (continuousOn_iff_continuous_restrict.mp hε).comp (hFirst.subtype_mk fun p => p.property.1)
  convert isOpen_lt hLen (hRad.pow 2) using 1
  ext p
  exact and_iff_right p.property

/-- Coste 6.11 for a free-coordinate chart with a smooth exhaustion, at
differentiability orders where normal addition has a differentiable local
inverse. The normal tube has a positive definable radius of the original
smoothness order. -/
theorem exists_definable_tubularNeighborhood_with_smooth_radius (T : SmoothCellChart S k d A)
    (E : DefinableSmoothExhaustion S k T.domain) {r : ℕ} (hrPos : 0 < r) (hr : r + 1 ≤ k) :
    ∃ ε : Rn n → ℝ, S.DefinableMap A ε ∧ ContDiffOn ℝ k (ε ∘ T.param) T.domain ∧
      (∀ x ∈ A, 0 < ε x) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ r g Ω ∧
          MapsTo g Ω (T.normalEuclideanTube ε) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω := by
  obtain ⟨W, hWDef, hWOpen, hZero, Ω, _, hΩOpen, _, g, hgDef, hgDiff, hgMap, hBij, hInv⟩ :=
    T.exists_definable_tubularNeighborhood hrPos hr
  obtain ⟨ψ, hψDef, hψ, hψPos, hFits⟩ :=
    S.exists_definable_continuous_radius_for_open hWDef hWOpen (fun x hx => (hZero x hx).2)
  have hψCoordDef : S.DefinableMap T.domain (ψ ∘ T.param) :=
    S.definable_comp T.definable_param hψDef (mapsTo_univ _ _)
  have hψCoord : ContinuousOn (ψ ∘ T.param) T.domain :=
    hψ.comp_continuousOn T.contDiffOn_param.continuousOn
  obtain ⟨φ, hφDef, hφ, hφBounds⟩ := E.exists_positive_minorant_of_continuousOn hψCoordDef hψCoord
    (fun z hz => hψPos _ (T.bijOn_param.mapsTo hz))
  let ε := φ ∘ T.coord
  have hεDef : S.DefinableMap A ε :=
    S.definable_comp (T.definable_coord T.definable_carrier) hφDef T.coord_mapsTo
  have hεSmooth : ContDiffOn ℝ k (ε ∘ T.param) T.domain := by
    refine hφ.congr fun z hz => ?_
    exact congrArg φ (T.leftInvOn_coord hz)
  have hε : ContinuousOn ε A :=
    hφ.continuousOn.comp T.contDiff_coord.continuous.continuousOn T.coord_mapsTo
  have hεBounds (x : Rn n) (hx : x ∈ A) : 0 < ε x ∧ ε x < ψ x := by
    have h := hφBounds _ (T.coord_mapsTo hx)
    change 0 < ε x ∧ ε x < ψ (T.param (T.coord x)) at h
    rwa [T.rightInvOn_coord hx] at h
  have hTubeFits : T.normalEuclideanTube ε ⊆ W := by
    intro p hp
    have hx : p.1 ∈ A := hp.1.1
    have hPos := (hεBounds _ hx).1
    have hLen : ‖p.2‖ < ε p.1 :=
      (sq_lt_sq₀ (norm_nonneg _) hPos.le).mp ((norm_sq_le_dotProduct_self p.2).trans_lt hp.2)
    exact hFits p.1 hx p.2 (hLen.trans (hεBounds _ hx).2)
  have hId : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hLenDef : S.DefinableMap (univ : Set (Rn n)) (fun v => dotProduct v v) :=
    OMinStructure.definableMap_dotProduct (S := S) (A := (univ : Set (Rn n))) S.definable_univ hId hId
  have hLen : Continuous (fun v : Rn n => dotProduct v v) :=
    (continuous_dotProduct_rn n).comp (continuous_id.prodMk continuous_id)
  have hεSqDef : S.DefinableMap A (fun x => ε x ^ 2) := by
    simpa only [pow_two] using OMinStructure.definableMap_mul hεDef hεDef
  have hεSqPos (x : Rn n) (hx : x ∈ A) : 0 < ε x ^ 2 := pow_pos (hεBounds x hx).1 _
  obtain ⟨Ω', _, hΩ'Def, hΩ'Open, hAΩ', hgDef', hgDiff', hgMap', hBij', hInv'⟩ :=
    T.restrict_tubularNeighborhood_to_sublevel hΩOpen hgDef hgDiff hgMap hBij hInv hZero
      hLenDef hLen (by simp [dotProduct]) hεSqDef (hε.pow 2) hεSqPos hTubeFits
  exact ⟨ε, hεDef, hεSmooth, fun x hx => (hεBounds x hx).1, Ω', hΩ'Def, hΩ'Open, hAΩ',
    g, hgDef', hgDiff', hgMap', hBij', hInv'⟩

end SmoothCellChart

namespace IsSmoothCylindricalCell

/-- A smooth cylindrical cell of order `k ≥ 2` has a definable tubular
neighborhood with a `C^k` radius and a `C^(k-1)` inverse to normal addition. -/
theorem exists_definable_tubularNeighborhood {S : OMinStructure} {k n : ℕ}
    {C : CellOf S.Definable n} (hC : IsSmoothCylindricalCell S k C) (hk : 1 < k) :
    ∃ T : SmoothCellChart S k C.shape.dim C.carrier,
      ∃ ε : Rn n → ℝ, S.DefinableMap C.carrier ε ∧ ContDiffOnCell S k C ε ∧
        (∀ x ∈ C.carrier, 0 < ε x) ∧
        ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ C.carrier ⊆ Ω ∧
          ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧
            MapsTo g Ω (T.normalEuclideanTube ε) ∧
            BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω ∧
            InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalEuclideanTube ε) Ω := by
  obtain ⟨T, ⟨E⟩⟩ := hC.exists_chart_with_exhaustion
  obtain ⟨ε, hεDef, hε, hPos, Ω, hΩDef, hΩOpen, hAΩ, g, hgDef, hgSmooth, hgMap, hBij, hInv⟩ :=
    T.exists_definable_tubularNeighborhood_with_smooth_radius E (r := k - 1) (by omega) (by omega)
  exact ⟨T, ε, hεDef, ⟨T, hε⟩, hPos, Ω, hΩDef, hΩOpen, hAΩ, g, hgDef, hgSmooth, hgMap, hBij, hInv⟩

end IsSmoothCylindricalCell

end LeanOMIN
