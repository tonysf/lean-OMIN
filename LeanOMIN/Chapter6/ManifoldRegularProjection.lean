import LeanOMIN.Chapter6.DefinableSmoothManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Function
open scoped Topology

namespace LeanOMIN

/-- Projection onto a choice of distinct ambient coordinates. -/
noncomputable def freeCoordinateProjection {d n : ℕ} (e : Fin d ↪ Fin n) : Rn n →L[ℝ] Rn d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

@[simp] theorem freeCoordinateProjection_apply {d n : ℕ} (e : Fin d ↪ Fin n) (x : Rn n) :
    freeCoordinateProjection e x = x ∘ e := rfl

theorem dist_freeCoordinateProjection_le {d n : ℕ} (e : Fin d ↪ Fin n) (x y : Rn n) :
    dist (freeCoordinateProjection e x) (freeCoordinateProjection e y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x - y) (e i)

/-- A coordinate projection is regular where it is injective on the
tangent space. -/
def regularProjectionLocus {d n : ℕ} (A : Set (Rn n)) (e : Fin d ↪ Fin n) : Set (Rn n) :=
  {x ∈ A | ∀ w, (x, w) ∈ manifoldTangentBundle A → freeCoordinateProjection e w = 0 → w = 0}

namespace OMinStructure

theorem definable_regularProjectionLocus (S : OMinStructure) {d n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (e : Fin d ↪ Fin n) : S.Definable (regularProjectionLocus A e) := by
  let D := (univ : Set (Rn n × Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hz : S.DefinableMap D Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hD
  have hπ : S.DefinableMap D (fun p => freeCoordinateProjection e p.2) :=
    S.definableMap_coordinateEmbedding (e.trans (Fin.natAddEmb n)) hD
  have hZ := S.definable_eq_of_definableMaps
    (definableMap_dist hz (S.definable_const D (0 : Rn n) hD))
    (S.definable_const D (0 : ℝ) hD)
  have hP := S.definable_eq_of_definableMaps
    (definableMap_dist hπ (S.definable_const D (0 : Rn d) hD))
    (S.definable_const D (0 : ℝ) hD)
  let bad (x w : Rn n) := (x, w) ∈ manifoldTangentBundle A ∧ freeCoordinateProjection e w = 0 ∧ w ≠ 0
  have hBad : DefinableSetOf S.Definable {p : Rn n × Rn n | bad p.1 p.2} := by
    change S.Definable (encodeSet (Rn n × Rn n) {p | bad p.1 p.2})
    convert S.definable_inter (S.definable_manifoldTangentBundle hA)
      (S.definable_inter hP (S.definable_compl hZ)) using 1
    ext z
    let p := (RnEncoding.equiv (α := Rn n × Rn n)).symm z
    change ((p.1, p.2) ∈ manifoldTangentBundle A ∧ freeCoordinateProjection e p.2 = 0 ∧ p.2 ≠ 0) ↔
      p ∈ manifoldTangentBundle A ∧
        (p ∈ D ∧ dist (freeCoordinateProjection e p.2) 0 = 0) ∧ ¬ (p ∈ D ∧ dist p.2 0 = 0)
    simp only [D, mem_univ, true_and, dist_eq_zero, Prod.eta]
  have hEx := S.definable_existsLast hBad
  convert S.definable_inter hA (S.definable_compl hEx) using 1
  ext x
  change (x ∈ A ∧ ∀ w, (x, w) ∈ manifoldTangentBundle A → freeCoordinateProjection e w = 0 → w = 0) ↔
    x ∈ A ∧ ¬ ∃ w, bad x w
  simp only [bad, not_exists, not_and, not_not]

end OMinStructure

namespace SmoothCellChart

/-- A smooth left inverse to a free-coordinate projection on a definable
carrier gives a chart as soon as the projection's image is open. -/
noncomputable def ofProjectionLeftInverse {S : OMinStructure} {k d n : ℕ} {C : Set (Rn n)}
    (e : Fin d ↪ Fin n) {g : Rn d → Rn n} (hC : S.Definable C)
    (hOpen : IsOpen (freeCoordinateProjection e '' C))
    (hLeft : LeftInvOn g (freeCoordinateProjection e) C)
    (hg : ContDiffOn ℝ k g (freeCoordinateProjection e '' C)) : SmoothCellChart S k d C := by
  let π := freeCoordinateProjection e
  have hπ : S.DefinableMap C π := S.definableMap_coordinateEmbedding e hC
  have hBij : BijOn π C (π '' C) := hLeft.injOn.bijOn_image
  refine ⟨e, π '' C, S.definable_image hπ, hOpen, g,
    S.definableMap_inverseOn hπ hBij.mapsTo hLeft hBij.surjOn, hg, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hLeft hx).symm ▸ hx
    · exact (show LeftInvOn π g (π '' C) from hLeft.rightInvOn_image).injOn
    · intro x hx
      exact ⟨π x, mem_image_of_mem π hx, hLeft hx⟩
  · exact hLeft.rightInvOn_image

theorem mem_regularProjectionLocus {S : OMinStructure} {k d n : ℕ} {A U : Set (Rn n)}
    (T : SmoothCellChart S k d (A ∩ U)) (hk : 0 < k) (hU : IsOpen U)
    {x : Rn n} (hx : x ∈ A ∩ U) : x ∈ regularProjectionLocus A T.coordinates := by
  refine ⟨hx.1, fun w hw he => ?_⟩
  obtain ⟨v, rfl⟩ := (T.mem_manifoldTangentBundle_iff hk hU hx).mp hw
  have hLeft := T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx) v
  change freeCoordinateProjection T.coordinates (fderiv ℝ T.param (T.coord x) v) = 0 at he
  change fderiv ℝ T.param (T.coord x) v = 0
  change freeCoordinateProjection T.coordinates (fderiv ℝ T.param (T.coord x) v) = v at hLeft
  rw [he] at hLeft
  rw [← hLeft, map_zero]

end SmoothCellChart

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Every regular coordinate projection gives local free coordinates
on a definable ambient ball. -/
theorem exists_ball_chart_of_regularProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {e : Fin d ↪ Fin n} {x : Rn n} (hx : x ∈ regularProjectionLocus A e) :
    ∃ r > 0, ∃ T : SmoothCellChart S k d (A ∩ Metric.ball x r), T.coordinates = e := by
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx.1
  let π := freeCoordinateProjection e
  let z := T.coord x
  have hxAU : x ∈ A ∩ U := ⟨hx.1, hxU⟩
  have hz : z ∈ T.domain := T.coord_mapsTo hxAU
  have hzT : T.param z = x := T.rightInvOn_coord hxAU
  let F := π ∘ T.param
  let L := π.comp (fderiv ℝ T.param z)
  have hF : HasFDerivAt F L z := (π.hasFDerivAt (x := T.param z)).comp z (T.hasFDerivAt_param hk hz)
  have hL : Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hTan : (x, fderiv ℝ T.param z v) ∈ manifoldTangentBundle A :=
      (T.mem_manifoldTangentBundle_iff hk hU hxAU).mpr ⟨v, rfl⟩
    have he := hx.2 _ hTan hv
    have hLeft := T.coordLinearMap_leftInverse_fderiv_param hk hz v
    change T.coordLinearMap (fderiv ℝ T.param z v) = v at hLeft
    rw [he, map_zero] at hLeft
    exact hLeft.symm
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hL
  let D := (LinearEquiv.ofBijective L.toLinearMap ⟨hL, hSurj⟩).toContinuousLinearEquiv
  have hFD : HasFDerivAt F (D : Rn d →L[ℝ] Rn d) z := hF
  have hFs : ContDiffAt ℝ k F z :=
    π.contDiff.contDiffAt.comp z (T.contDiffOn_param.contDiffAt (T.isOpen_domain.mem_nhds hz))
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk
  let E := hFs.toOpenPartialHomeomorph F hFD hk'
  have hzE : z ∈ E.source := hFs.mem_toOpenPartialHomeomorph_source hFD hk'
  have hyE : π x ∈ E.target := by
    have he := hFs.image_mem_toOpenPartialHomeomorph_target hFD hk'
    rwa [show F z = π x from congrArg π hzT] at he
  have hzInv : E.symm (π x) = z := by
    have he := E.left_inv hzE
    change E.symm (F z) = z at he
    rwa [show F z = π x from congrArg π hzT] at he
  have hInvAt : ContDiffAt ℝ k E.symm (π x) := by
    have he := hFs.to_localInverse hFD hk'
    change ContDiffAt ℝ k E.symm (F z) at he
    rwa [show F z = π x from congrArg π hzT] at he
  obtain ⟨N, hN, hNDiff⟩ := hInvAt.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVN, hVOpen, hxV⟩ := mem_nhds_iff.mp hN
  let W := (E.target ∩ E.symm ⁻¹' T.domain) ∩ V
  have hW : IsOpen W :=
    (E.continuousOn_symm.isOpen_inter_preimage E.open_target T.isOpen_domain).inter hVOpen
  have hxW : π x ∈ W := ⟨⟨hyE, show E.symm (π x) ∈ T.domain from hzInv.symm ▸ hz⟩, hxV⟩
  let g := T.param ∘ E.symm
  have hg : ContDiffOn ℝ k g W := T.contDiffOn_param.comp (hNDiff.mono fun _ hy => hVN hy.2)
    (fun _ hy => hy.1.2)
  let O := (U ∩ T.coord ⁻¹' E.source) ∩ π ⁻¹' W
  have hO : IsOpen O := (hU.inter (E.open_source.preimage T.contDiff_coord.continuous)).inter
    (hW.preimage π.continuous)
  have hxO : x ∈ O := ⟨⟨hxU, hzE⟩, hxW⟩
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO x hxO
  let C := A ∩ Metric.ball x r
  have hC : S.Definable C := S.definable_inter hM.definable_carrier (S.definableOpenBall x r)
  have hLeft : LeftInvOn g π C := by
    intro y hy
    have hyO : y ∈ O := hBall hy.2
    have hyAU : y ∈ A ∩ U := ⟨hy.1, hyO.1.1⟩
    have hT := T.rightInvOn_coord hyAU
    have hInv := E.left_inv hyO.1.2
    change E.symm (π (T.param (T.coord y))) = T.coord y at hInv
    rw [hT] at hInv
    change T.param (E.symm (π y)) = y
    rw [hInv, hT]
  have hImg : π '' C = W ∩ g ⁻¹' Metric.ball x r := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(hBall hv.2).2, ?_⟩
      change g (π v) ∈ Metric.ball x r
      rw [hLeft hv]
      exact hv.2
    · rintro ⟨hyW, hyBall⟩
      have hG : g y ∈ A ∩ U := T.bijOn_param.mapsTo hyW.1.2
      refine ⟨g y, ⟨hG.1, hyBall⟩, ?_⟩
      exact E.right_inv hyW.1.1
  have hOpen : IsOpen (π '' C) := by
    rw [hImg]
    exact hg.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball
  have hg' : ContDiffOn ℝ k g (π '' C) := by
    rw [hImg]
    exact hg.mono inter_subset_left
  exact ⟨r, hr, SmoothCellChart.ofProjectionLeftInverse e hC hOpen hLeft hg', rfl⟩

end IsDefinableSmoothManifold

end LeanOMIN
