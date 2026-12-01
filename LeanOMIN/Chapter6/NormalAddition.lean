import LeanOMIN.Chapter6.NormalCharts
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open Set Function

namespace LeanOMIN.SmoothCellChart

noncomputable section

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Normal addition in chart coordinates on the complementary subspace. -/
def normalAddition (T : SmoothCellChart S k d A) (p : Rn d × T.normalModel) : Rn n :=
  T.param p.1 + T.normalFrame p.1 p.2

theorem contDiffOn_normalAddition (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.normalAddition (T.domain ×ˢ (univ : Set T.normalModel)) := by
  let e : (Rn d × T.normalModel) →L[ℝ] (Rn d × Rn n) :=
    (ContinuousLinearMap.fst ℝ (Rn d) T.normalModel).prod
      (T.normalModel.subtypeL.comp (ContinuousLinearMap.snd ℝ (Rn d) T.normalModel))
  have hMap : MapsTo e (T.domain ×ˢ (univ : Set T.normalModel)) (T.domain ×ˢ univ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  have h := (T.contDiffOn_normalParam hr).comp e.contDiff.contDiffOn hMap
  exact h.fst.add h.snd

/-- The first variation of normal addition at the zero section. -/
def normalSumLinearMap (T : SmoothCellChart S k d A) (z : Rn d) :
    (Rn d × T.normalModel) →L[ℝ] Rn n :=
  (fderiv ℝ T.param z).comp (ContinuousLinearMap.fst ℝ (Rn d) T.normalModel) +
    (T.normalFrame z).comp (T.normalModel.subtypeL.comp (ContinuousLinearMap.snd ℝ (Rn d) T.normalModel))

@[simp] theorem normalSumLinearMap_apply (T : SmoothCellChart S k d A) (z : Rn d)
    (p : Rn d × T.normalModel) :
    T.normalSumLinearMap z p = fderiv ℝ T.param z p.1 + T.normalFrame z p.2 := rfl

theorem hasFDerivAt_normalAddition_zero (T : SmoothCellChart S k d A) (hk : 1 < k)
    {z : Rn d} (hz : z ∈ T.domain) :
    HasFDerivAt T.normalAddition (T.normalSumLinearMap z) (z, 0) := by
  let p : Rn d × T.normalModel := (z, 0)
  let fst := ContinuousLinearMap.fst ℝ (Rn d) T.normalModel
  let snd := T.normalModel.subtypeL.comp (ContinuousLinearMap.snd ℝ (Rn d) T.normalModel)
  have hParam := (T.hasFDerivAt_param (by omega) hz).comp p fst.hasFDerivAt
  have hFrame : DifferentiableAt ℝ T.normalFrame z :=
    ((T.contDiffOn_normalFrame (r := 1) hk).contDiffAt (T.isOpen_domain.mem_nhds hz)).differentiableAt_one
  have hC := hFrame.hasFDerivAt.comp p fst.hasFDerivAt
  have hSnd : HasFDerivAt (fun q => snd q) snd p := snd.hasFDerivAt
  have hSum := hParam.add (hC.clm_apply hSnd)
  refine hSum.congr_fderiv ?_
  have hs : snd p = 0 := rfl
  rw [hs, map_zero, add_zero]
  rfl

theorem finrank_free_add_normal (T : SmoothCellChart S k d A) :
    d + Module.finrank ℝ T.normalModel = n := by
  have hSurj : Surjective T.coordLinearMap.toLinearMap := T.coordLinearMap_leftInverse_freeCoordinateLift.surjective
  have hRange : T.coordLinearMap.toLinearMap.range = (⊤ : Submodule ℝ (Rn d)) :=
    LinearMap.range_eq_top.mpr hSurj
  have hd : Module.finrank ℝ T.coordLinearMap.toLinearMap.range = d :=
    (congrArg (fun P : Submodule ℝ (Rn d) => Module.finrank ℝ P) hRange).trans
      ((finrank_top ℝ (Rn d)).trans (Module.finrank_fin_fun ℝ))
  have he := T.coordLinearMap.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ T.coordLinearMap.toLinearMap.range + Module.finrank ℝ T.normalModel =
    Module.finrank ℝ (Rn n) at he
  simpa only [hd, Module.finrank_fin_fun] using he

theorem normalSumLinearMap_injective (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) : Injective (T.normalSumLinearMap z) := by
  change Injective (T.normalSumLinearMap z).toLinearMap
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change fderiv ℝ T.param z p.1 + T.normalFrame z p.2 = 0 at hp
  have he : fderiv ℝ T.param z p.1 = -T.normalFrame z p.2 := add_eq_zero_iff_eq_neg.mp hp
  have hOrth := T.dotProduct_normalFrame_fderiv hk hz (p.2 : Rn n) p.1
  rw [he, dotProduct_neg, neg_eq_zero] at hOrth
  have hN := dotProduct_self_eq_zero.mp hOrth
  have hp2 := T.normalModelProjection_normalFrame z p.2.property
  rw [hN, map_zero] at hp2
  have hD : fderiv ℝ T.param z p.1 = 0 := by rw [he, hN, neg_zero]
  have hp1 := T.coordLinearMap_leftInverse_fderiv_param hk hz p.1
  rw [hD, map_zero] at hp1
  exact Prod.ext hp1.symm (Subtype.ext hp2.symm)

/-- Tangent and normal variation give complementary directions at the zero section. -/
def normalSumLinearEquiv (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) : (Rn d × T.normalModel) ≃L[ℝ] Rn n := by
  let L := T.normalSumLinearMap z
  have hi : Injective L.toLinearMap := T.normalSumLinearMap_injective hk hz
  have hDim : Module.finrank ℝ (Rn d × T.normalModel) = Module.finrank ℝ (Rn n) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, T.finrank_free_add_normal]
  have hs : Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hi
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv

@[simp] theorem normalSumLinearEquiv_apply (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) (p : Rn d × T.normalModel) :
    T.normalSumLinearEquiv hk hz p = T.normalSumLinearMap z p := rfl

/-- Normal addition has a `C^r` local inverse at a point with invertible differential. -/
theorem exists_localNormalAdditionHomeomorph_of_hasFDerivAt (T : SmoothCellChart S k d A) {r : ℕ}
    (hrPos : 0 < r) (hr : r + 1 ≤ k) {p : Rn d × T.normalModel} (hp : p.1 ∈ T.domain)
    {L : (Rn d × T.normalModel) ≃L[ℝ] Rn n}
    (hF : HasFDerivAt T.normalAddition (L : (Rn d × T.normalModel) →L[ℝ] Rn n) p) :
    ∃ e : OpenPartialHomeomorph (Rn d × T.normalModel) (Rn n),
      (e : (Rn d × T.normalModel) → Rn n) = T.normalAddition ∧ p ∈ e.source ∧
      T.normalAddition p ∈ e.target ∧ ContDiffAt ℝ r e.symm (T.normalAddition p) := by
  have hOpen : IsOpen (T.domain ×ˢ (univ : Set T.normalModel)) := T.isOpen_domain.prod isOpen_univ
  have hSmooth : ContDiffAt ℝ r T.normalAddition p :=
    (T.contDiffOn_normalAddition hr).contDiffAt (hOpen.mem_nhds ⟨hp, mem_univ _⟩)
  have hr' : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hrPos)
  exact ⟨hSmooth.toOpenPartialHomeomorph T.normalAddition hF hr', rfl,
    hSmooth.mem_toOpenPartialHomeomorph_source hF hr',
    hSmooth.image_mem_toOpenPartialHomeomorph_target hF hr', hSmooth.to_localInverse hF hr'⟩

/-- Normal addition is a local homeomorphism with a `C^r` inverse at each
zero-section point, for positive `r` with `r+1 ≤ k`. -/
theorem exists_localNormalAdditionHomeomorph (T : SmoothCellChart S k d A) {r : ℕ}
    (hrPos : 0 < r) (hr : r + 1 ≤ k) {z : Rn d} (hz : z ∈ T.domain) :
    ∃ e : OpenPartialHomeomorph (Rn d × T.normalModel) (Rn n),
      (e : (Rn d × T.normalModel) → Rn n) = T.normalAddition ∧ (z, 0) ∈ e.source ∧
      T.param z ∈ e.target ∧ ContDiffAt ℝ r e.symm (T.param z) := by
  let L := T.normalSumLinearEquiv (by omega : 0 < k) hz
  have hF : HasFDerivAt T.normalAddition (L : (Rn d × T.normalModel) →L[ℝ] Rn n) (z, 0) :=
    T.hasFDerivAt_normalAddition_zero (by omega) hz
  simpa only [normalAddition, Submodule.coe_zero, map_zero, add_zero] using
    T.exists_localNormalAdditionHomeomorph_of_hasFDerivAt hrPos hr hz hF

/-- Normal coordinates valued in the complementary normed subspace. -/
def normalCoordModel (T : SmoothCellChart S k d A) : (Rn n × Rn n) →L[ℝ] (Rn d × T.normalModel) :=
  (T.coordLinearMap.comp (ContinuousLinearMap.fst ℝ (Rn n) (Rn n))).prod
    ((T.normalModelProjection.codRestrict _ T.normalModelProjection_mem).comp
      (ContinuousLinearMap.snd ℝ (Rn n) (Rn n)))

@[simp] theorem normalCoordModel_zero (T : SmoothCellChart S k d A) (x : Rn n) :
    T.normalCoordModel (x, 0) = (T.coord x, 0) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact T.normalModelProjection.map_zero

theorem normalAddition_normalCoordModel (T : SmoothCellChart S k d A) (hk : 0 < k)
    {p : Rn n × Rn n} (hp : p ∈ T.normalBundle) :
    T.normalAddition (T.normalCoordModel p) = p.1 + p.2 :=
  congrArg (fun q : Rn n × Rn n => q.1 + q.2) (T.rightInvOn_normalCoord hk hp)

/-- Normal addition is injective on the part of the normal bundle in a
sufficiently small ambient ball centered on the zero section. -/
theorem exists_injOn_normalAddition_ball (T : SmoothCellChart S k d A) (hk : 1 < k)
    {x : Rn n} (hx : x ∈ A) :
    ∃ ε > 0, InjOn (fun p : Rn n × Rn n => p.1 + p.2)
      (T.normalBundle ∩ Metric.ball (x, 0) ε) := by
  obtain ⟨e, he, hSource, _, _⟩ :=
    T.exists_localNormalAdditionHomeomorph (r := 1) (by decide) hk (T.coord_mapsTo hx)
  have hOpen : IsOpen (T.normalCoordModel ⁻¹' e.source) := e.open_source.preimage T.normalCoordModel.continuous
  have hCenter : (x, 0) ∈ T.normalCoordModel ⁻¹' e.source := by
    change T.normalCoordModel (x, 0) ∈ e.source
    rwa [T.normalCoordModel_zero]
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen _ hCenter
  refine ⟨ε, hε, ?_⟩
  intro p hp q hq hEq
  have hk' : 0 < k := by omega
  have hEq' : e (T.normalCoordModel p) = e (T.normalCoordModel q) := by
    change (e : (Rn d × T.normalModel) → Rn n) (T.normalCoordModel p) = e (T.normalCoordModel q)
    rw [he, T.normalAddition_normalCoordModel hk' hp.1, T.normalAddition_normalCoordModel hk' hq.1]
    exact hEq
  have hCoord := e.injOn (hBall hp.2) (hBall hq.2) hEq'
  exact (T.rightInvOn_normalCoord hk').injOn hp.1 hq.1
    (congrArg (fun p : Rn d × T.normalModel => (p.1, (p.2 : Rn n))) hCoord)

end

end LeanOMIN.SmoothCellChart
