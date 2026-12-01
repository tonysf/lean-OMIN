import LeanOMIN.Chapter6.FreeCoordinatesSubmodule

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- An injective linear map between finite coordinate spaces admits a
coordinate projection whose composition with it is an equivalence. -/
theorem exists_equiv_freeCoordinates_of_injective {d n : ℕ} (L : Rn d →L[ℝ] Rn n)
    (hL : Injective L) :
    ∃ (e : Fin d ↪ Fin n) (E : Rn d ≃L[ℝ] Rn d),
      (E : Rn d →L[ℝ] Rn d) = (freeCoordinateProjection e).comp L := by
  let K := L.toLinearMap.range
  have hK : Module.finrank ℝ K = d :=
    (LinearMap.finrank_range_of_inj (show Injective L.toLinearMap from hL)).trans
      (Module.finrank_fin_fun ℝ)
  have hProj := exists_freeCoordinates_submodule K
  rw [hK] at hProj
  obtain ⟨e, he⟩ := hProj
  let P := (freeCoordinateProjection e).comp L
  have hInj : Injective P.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact hL ((he (L x) ⟨x, rfl⟩ hx).trans L.map_zero.symm)
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hInj
  exact ⟨e, (LinearEquiv.ofBijective P.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, rfl⟩

/-- A smooth local immersion parametrizing a definable carrier with a
continuous inverse yields a free-coordinate chart on a neighborhood.
The inverse coordinate map is definable through the definable carrier. -/
theorem exists_ball_smoothCellChart_of_localImmersion
    {S : OMinStructure} {k d n : ℕ} {A U : Set (Rn n)} {D : Set (Rn d)}
    {f : Rn d → Rn n} {g : Rn n → Rn d} {x : Rn n}
    (hk : 0 < k) (hA : S.Definable A) (hx : x ∈ A ∩ U) (hU : IsOpen U) (hD : IsOpen D)
    (hf : ContDiffOn ℝ k f D) (hBij : BijOn f D (A ∩ U))
    (hg : ContinuousOn g (A ∩ U)) (hInv : InvOn g f D (A ∩ U))
    (hImm : Injective (fderiv ℝ f (g x))) :
    ∃ r > 0, Nonempty (SmoothCellChart S k d (A ∩ Metric.ball x r)) := by
  let z := g x
  have hGMap : MapsTo g (A ∩ U) D := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hBij.surjOn hy
    rwa [hInv.1 hw]
  have hz : z ∈ D := hGMap hx
  have hRound : f z = x := hInv.2 hx
  let L := fderiv ℝ f z
  obtain ⟨e, L', hL'⟩ := exists_equiv_freeCoordinates_of_injective L hImm
  let π := freeCoordinateProjection e
  let F := π ∘ f
  have hF : ContDiffAt ℝ k F z :=
    π.contDiff.contDiffAt.comp z (hf.contDiffAt (hD.mem_nhds hz))
  have hDeriv : HasFDerivAt F (L' : Rn d →L[ℝ] Rn d) z := by
    rw [hL']
    exact π.hasFDerivAt.comp z
      (((hf.differentiableOn (by exact_mod_cast hk.ne') z hz).differentiableAt
        (hD.mem_nhds hz)).hasFDerivAt)
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hk.ne'
  let E := hF.toOpenPartialHomeomorph F hDeriv hk'
  have hFEq : F z = π x := congrArg π hRound
  have hzE : z ∈ E.source := hF.mem_toOpenPartialHomeomorph_source hDeriv hk'
  have hyE : π x ∈ E.target := by rw [← hFEq]; exact E.map_source hzE
  have hRoundE : E.symm (π x) = z := by rw [← hFEq]; exact E.left_inv hzE
  have hInverseAt : ContDiffAt ℝ k E.symm (π x) := by
    rw [← hFEq]
    exact hF.to_localInverse hDeriv hk'
  obtain ⟨N, hN, hSmoothN⟩ := hInverseAt.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVN, hVOpen, hxV⟩ := mem_nhds_iff.mp hN
  let W := (E.target ∩ E.symm ⁻¹' D) ∩ V
  have hW : IsOpen W :=
    (E.continuousOn_symm.isOpen_inter_preimage E.open_target hD).inter hVOpen
  have hxW : π x ∈ W := ⟨⟨hyE, show E.symm (π x) ∈ D from hRoundE.symm ▸ hz⟩, hxV⟩
  let chartParam := f ∘ E.symm
  have hParam : ContDiffOn ℝ k chartParam W :=
    hf.comp (hSmoothN.mono fun _ hy => hVN hy.2) (fun _ hy => hy.1.2)
  have hNear : ∀ᶠ y in 𝓝[A ∩ U] x, g y ∈ E.source :=
    (hg x hx).tendsto (E.open_source.mem_nhds hzE)
  obtain ⟨O, hO, hOOpen, hxO⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hNear)
  have hOpen : IsOpen ((U ∩ O) ∩ π ⁻¹' W) := (hU.inter hOOpen).inter (hW.preimage π.continuous)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen x ⟨⟨hx.2, hxO⟩, hxW⟩
  let C := A ∩ Metric.ball x r
  have hC : S.Definable C := S.definable_inter hA (S.definableOpenBall x r)
  have hLeft : LeftInvOn chartParam π C := by
    intro y hy
    have hyO := hBall hy.2
    have hyAU : y ∈ A ∩ U := ⟨hy.1, hyO.1.1⟩
    have hGSource : g y ∈ E.source := hO hyO.1.2 hyAU
    have hRight := hInv.2 hyAU
    have hLeft := E.left_inv hGSource
    change E.symm (π (f (g y))) = g y at hLeft
    rw [hRight] at hLeft
    change f (E.symm (π y)) = y
    rw [hLeft, hRight]
  have hImage : π '' C = W ∩ chartParam ⁻¹' Metric.ball x r := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(hBall hq.2).2, ?_⟩
      change chartParam (π q) ∈ Metric.ball x r
      rw [hLeft hq]
      exact hq.2
    · rintro ⟨hyW, hyBall⟩
      have hY : chartParam y ∈ A ∩ U := hBij.mapsTo hyW.1.2
      exact ⟨chartParam y, ⟨hY.1, hyBall⟩, E.right_inv hyW.1.1⟩
  have hCImageOpen : IsOpen (π '' C) := by
    rw [hImage]
    exact hParam.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball
  have hParam' : ContDiffOn ℝ k chartParam (π '' C) := by
    rw [hImage]
    exact hParam.mono inter_subset_left
  exact ⟨r, hr, ⟨SmoothCellChart.ofProjectionLeftInverse e hC hCImageOpen hLeft hParam'⟩⟩

/-- The definable smooth manifold definition agrees with the description by
smooth immersive parametrizations with continuous inverses. -/
theorem isDefinableSmoothManifold_iff_localImmersionCharts
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)} (hk : 0 < k) :
    IsDefinableSmoothManifold S k d A ↔ S.Definable A ∧
      ∀ x ∈ A, ∃ (U : Set (Rn n)) (D : Set (Rn d)) (f : Rn d → Rn n) (g : Rn n → Rn d),
        x ∈ U ∧ IsOpen U ∧ IsOpen D ∧ ContDiffOn ℝ k f D ∧ BijOn f D (A ∩ U) ∧
          ContinuousOn g (A ∩ U) ∧ InvOn g f D (A ∩ U) ∧ Injective (fderiv ℝ f (g x)) := by
  constructor
  · intro hM
    refine ⟨hM.definable_carrier, fun x hx => ?_⟩
    obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx
    exact ⟨U, T.domain, T.param, T.coord, hxU, hU, T.isOpen_domain, T.contDiffOn_param,
      T.bijOn_param, T.contDiff_coord.continuous.continuousOn,
      ⟨T.leftInvOn_coord, T.rightInvOn_coord⟩,
      (T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo ⟨hx, hxU⟩)).injective⟩
  · rintro ⟨hA, hCharts⟩
    refine ⟨hA, fun x hx => ?_⟩
    obtain ⟨U, D, f, g, hxU, hU, hD, hf, hBij, hg, hInv, hImm⟩ := hCharts x hx
    obtain ⟨r, hr, hT⟩ :=
      exists_ball_smoothCellChart_of_localImmersion hk hA ⟨hx, hxU⟩ hU hD hf hBij hg hInv hImm
    exact ⟨Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball, hT⟩

end LeanOMIN
