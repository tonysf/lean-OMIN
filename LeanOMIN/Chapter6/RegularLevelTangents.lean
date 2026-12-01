import LeanOMIN.Chapter6.RegularLevelSets
import LeanOMIN.Chapter6.NormalCharts

open Set Function Filter
open scoped Topology

namespace LeanOMIN

theorem coordinateAdjoint_injective_of_surjective {m n : ℕ} {L : Rn n →L[ℝ] Rn m}
    (hL : Surjective L) : Injective (coordinateAdjoint L) := by
  change Injective (coordinateAdjoint L).toLinearMap
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨w, hw⟩ := hL v
  change coordinateAdjoint L v = 0 at hv
  have he := coordinateAdjoint_dotProduct L v w
  rw [hv, zero_dotProduct, hw] at he
  exact dotProduct_self_eq_zero.mp he.symm

/-- For a surjective linear map, annihilating the kernel is equivalent
to having a unique representation by its coordinate adjoint. -/
theorem existsUnique_coordinateAdjoint_iff_annihilates_ker {m n : ℕ}
    {L : Rn n →L[ℝ] Rn m} (hL : Surjective L) (v : Rn n) :
    (∃! multiplier : Rn m, coordinateAdjoint L multiplier = v) ↔
      ∀ w : Rn n, L w = 0 → dotProduct v w = 0 := by
  constructor
  · rintro ⟨multiplier, rfl, _⟩ w hw
    rw [coordinateAdjoint_dotProduct, hw, dotProduct_zero]
  · intro h
    obtain ⟨R, hR⟩ := L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
    let M := R.toContinuousLinearMap
    let multiplier := coordinateAdjoint M v
    have hLM (u : Rn m) : L (M u) = u :=
      congrArg (fun N : Rn m →ₗ[ℝ] Rn m => N u) hR
    have hPair (w : Rn n) : dotProduct (coordinateAdjoint L multiplier) w = dotProduct v w := by
      have hDiff : L (w - M (L w)) = 0 := by rw [map_sub, hLM, sub_self]
      have hZero := h (w - M (L w)) hDiff
      rw [dotProduct_sub, sub_eq_zero] at hZero
      rw [coordinateAdjoint_dotProduct, show multiplier = coordinateAdjoint M v from rfl, coordinateAdjoint_dotProduct]
      exact hZero.symm
    let u := coordinateAdjoint L multiplier
    have hSelf : dotProduct (u - v) (u - v) = 0 := by
      rw [sub_dotProduct, hPair (u - v), sub_self]
    have hEq : coordinateAdjoint L multiplier = v := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hSelf)
    exact ⟨multiplier, hEq, fun μ hμ => coordinateAdjoint_injective_of_surjective hL (hμ.trans hEq.symm)⟩

namespace SmoothCellChart

/-- The tangent space to a regular level is the kernel of the differential. -/
theorem tangentSpace_eq_ker_of_regularLevel {S : OMinStructure} {k m n : ℕ} (hk : 0 < k)
    {Ω U : Set (Rn n)} {F : Rn n → Rn m} {a : Rn m}
    (T : SmoothCellChart S k (n - m) ({x ∈ Ω | F x = a} ∩ U))
    {x : Rn n} (hx : x ∈ {y ∈ Ω | F y = a} ∩ U)
    (hF : DifferentiableAt ℝ F x) (hSurj : Surjective (fderiv ℝ F x)) :
    T.tangentSpace x = (fderiv ℝ F x).toLinearMap.ker := by
  let z := T.coord x
  let P := fderiv ℝ T.param z
  let L := fderiv ℝ F x
  have hz : z ∈ T.domain := T.coord_mapsTo hx
  have hRound : T.param z = x := T.rightInvOn_coord hx
  have hDF : HasFDerivAt F L (T.param z) := by rw [hRound]; exact hF.hasFDerivAt
  have hComp : HasFDerivAt (F ∘ T.param) (L.comp P) z := hDF.comp z (T.hasFDerivAt_param hk hz)
  have hEq : (fun _ : Rn (n - m) => a) =ᶠ[𝓝 z] F ∘ T.param := by
    filter_upwards [T.isOpen_domain.mem_nhds hz] with y hy
    exact (T.bijOn_param.mapsTo hy).1.2.symm
  have hZero := (hComp.congr_of_eventuallyEq hEq).unique (hasFDerivAt_const a z)
  have hLe : T.tangentSpace x ≤ L.toLinearMap.ker := by
    rintro _ ⟨w, rfl⟩
    change L (P w) = 0
    exact congrArg (fun H : Rn (n - m) →L[ℝ] Rn m => H w) hZero
  have hInj : Injective P.toLinearMap := (T.coordLinearMap_leftInverse_fderiv_param hk hz).injective
  have hTanDim : Module.finrank ℝ (T.tangentSpace x) = n - m :=
    (LinearMap.finrank_range_of_inj hInj).trans (Module.finrank_fin_fun ℝ)
  have hKer := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top ℝ (Rn m), Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hKer
  have hLeDim : Module.finrank ℝ L.toLinearMap.ker ≤ Module.finrank ℝ (T.tangentSpace x) := by
    rw [hTanDim]
    omega
  exact Submodule.eq_of_le_of_finrank_le hLe hLeDim

/-- Normals to a regular level have unique Lagrange multipliers. -/
theorem mem_manifoldNormalBundle_iff_coordinateAdjoint_regularLevel
    {S : OMinStructure} {k m n : ℕ} (hk : 0 < k)
    {Ω U : Set (Rn n)} {F : Rn n → Rn m} {a : Rn m} (hU : IsOpen U)
    (T : SmoothCellChart S k (n - m) ({x ∈ Ω | F x = a} ∩ U))
    {x v : Rn n} (hx : x ∈ {y ∈ Ω | F y = a} ∩ U)
    (hF : DifferentiableAt ℝ F x) (hSurj : Surjective (fderiv ℝ F x)) :
    (x, v) ∈ manifoldNormalBundle {y ∈ Ω | F y = a} ↔
      ∃! multiplier : Rn m, coordinateAdjoint (fderiv ℝ F x) multiplier = v := by
  rw [existsUnique_coordinateAdjoint_iff_annihilates_ker hSurj]
  have hTan (w : Rn n) : (x, w) ∈ manifoldTangentBundle {y ∈ Ω | F y = a} ↔ fderiv ℝ F x w = 0 := by
    rw [T.mem_manifoldTangentBundle_iff hk hU hx, T.tangentSpace_eq_ker_of_regularLevel hk hx hF hSurj]
    rfl
  constructor
  · exact fun h w hw => h.2 w ((hTan w).mpr hw)
  · exact fun h => ⟨hx.1, fun w hw => h w ((hTan w).mp hw)⟩

end SmoothCellChart

end LeanOMIN
