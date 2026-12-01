import LeanOMIN.Chapter6.CellTangents
import LeanOMIN.Chapter6.CoordinateGradient

open Filter Function Set
open scoped Topology

namespace LeanOMIN.SmoothCellChart

variable {S : OMinStructure} {k l d e n : ℕ} {A B : Set (Rn n)}

/-- An ambient vector represents the intrinsic differential if its coordinate
linear functional, applied after the chart differential, differentiates the
pullback of the function at the chart point. -/
def RepresentsDifferential (T : SmoothCellChart S k d A) (f : Rn n → ℝ) (x v : Rn n) : Prop :=
  HasFDerivAt (f ∘ T.param) ((coordinateLinearMap v).comp (fderiv ℝ T.param (T.coord x))) (T.coord x)

theorem representsDifferential_iff_dotProduct (T : SmoothCellChart S k d A)
    {f : Rn n → ℝ} {x v : Rn n} : T.RepresentsDifferential f x v ↔
      DifferentiableAt ℝ (f ∘ T.param) (T.coord x) ∧
      ∀ w : Rn d, fderiv ℝ (f ∘ T.param) (T.coord x) w =
        dotProduct v (fderiv ℝ T.param (T.coord x) w) := by
  unfold RepresentsDifferential
  constructor
  · intro h
    refine ⟨h.differentiableAt, fun w => ?_⟩
    rw [h.fderiv, ContinuousLinearMap.comp_apply, coordinateLinearMap_eq_dotProduct]
  · rintro ⟨hf, hPair⟩
    have he : fderiv ℝ (f ∘ T.param) (T.coord x) =
        (coordinateLinearMap v).comp (fderiv ℝ T.param (T.coord x)) := by
      ext w
      exact (hPair w).trans (coordinateLinearMap_eq_dotProduct _ _).symm
    rw [← he]
    exact hf.hasFDerivAt

private theorem fderiv_param_coordLinearMap_of_mem (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x w : Rn n} (hx : x ∈ A) (hw : w ∈ T.tangentSpace x) :
    fderiv ℝ T.param (T.coord x) (T.coordLinearMap w) = w := by
  rcases hw with ⟨u, rfl⟩
  exact congrArg (fderiv ℝ T.param (T.coord x))
    (T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx) u)

namespace RepresentsDifferential

variable {T : SmoothCellChart S k d A} {f : Rn n → ℝ} {v : Rn n}

/-- The intrinsic differential gives the derivative of composition with any
differentiable map that takes values locally in the carrier along its domain. -/
theorem hasFDerivWithinAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → Rn n} {γ' : E →L[ℝ] Rn n} {s : Set E} {p : E}
    (hRep : T.RepresentsDifferential f (γ p) v) (hk : 0 < k)
    (hγ : HasFDerivWithinAt γ γ' s p) (hUnique : UniqueDiffWithinAt ℝ s p) (hAt : γ p ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] p, γ q ∈ A) :
    HasFDerivWithinAt (f ∘ γ) ((coordinateLinearMap v).comp γ') s p := by
  unfold RepresentsDifferential at hRep
  have hCoord := (T.hasFDerivAt_coord (γ p)).comp_hasFDerivWithinAt p hγ
  have hPull := hRep.comp_hasFDerivWithinAt p hCoord
  have hMap : ((coordinateLinearMap v).comp (fderiv ℝ T.param (T.coord (γ p)))).comp
      (T.coordLinearMap.comp γ') = (coordinateLinearMap v).comp γ' := by
    ext w
    have hw := T.hasFDerivWithinAt_mem_tangentSpace hk hγ hUnique hAt hLocal w
    exact congrArg (coordinateLinearMap v) (T.fderiv_param_coordLinearMap_of_mem hk hAt hw)
  rw [hMap] at hPull
  have hEq : f ∘ γ =ᶠ[𝓝[s] p] (f ∘ T.param) ∘ T.coord ∘ γ :=
    hLocal.mono fun _ hq => congrArg f (T.rightInvOn_coord hq).symm
  exact hPull.congr_of_eventuallyEq hEq (congrArg f (T.rightInvOn_coord hAt).symm)

theorem hasFDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → Rn n} {γ' : E →L[ℝ] Rn n} {p : E}
    (hRep : T.RepresentsDifferential f (γ p) v) (hk : 0 < k)
    (hγ : HasFDerivAt γ γ' p) (hLocal : ∀ᶠ q in 𝓝 p, γ q ∈ A) :
    HasFDerivAt (f ∘ γ) ((coordinateLinearMap v).comp γ') p :=
  hasFDerivWithinAt_univ.mp
    (hRep.hasFDerivWithinAt_comp hk hγ.hasFDerivWithinAt uniqueDiffWithinAt_univ hLocal.self_of_nhds
      (by simpa only [nhdsWithin_univ] using hLocal))

/-- An ambient representative remains valid in a chart of a smaller carrier. -/
theorem restrict {x : Rn n} (hRep : T.RepresentsDifferential f x v)
    (V : SmoothCellChart S l e B) (hk : 0 < k) (hl : 0 < l) (hBA : B ⊆ A) (hx : x ∈ B) :
    V.RepresentsDifferential f x v := by
  have hz : V.coord x ∈ V.domain := V.coord_mapsTo hx
  have hLocal : ∀ᶠ z in 𝓝 (V.coord x), V.param z ∈ A := by
    filter_upwards [V.isOpen_domain.mem_nhds hz] with z hz'
    exact hBA (V.bijOn_param.mapsTo hz')
  have hRep' : T.RepresentsDifferential f (V.param (V.coord x)) v :=
    (V.rightInvOn_coord hx).symm ▸ hRep
  exact hRep'.hasFDerivAt_comp hk (V.hasFDerivAt_param hl hz) hLocal

/-- At an accumulation time of the return set, composing a curve with the
function differentiates by pairing its velocity with the representative. -/
theorem hasDerivWithinAt_comp {γ : ℝ → Rn n} {γ' : Rn n} {s : Set ℝ} {t : ℝ}
    (hRep : T.RepresentsDifferential f (γ t) v) (hk : 0 < k)
    (hγ : HasDerivWithinAt γ γ' s t) (hAcc : AccPt t (𝓟 s)) (hAt : γ t ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] t, γ q ∈ A) : HasDerivWithinAt (f ∘ γ) (dotProduct v γ') s t := by
  have hComp := hRep.hasFDerivWithinAt_comp hk hγ.hasFDerivWithinAt hAcc.uniqueDiffWithinAt hAt hLocal
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    coordinateLinearMap_eq_dotProduct] using hComp.hasDerivWithinAt

theorem dotProduct_eq_of_hasDerivWithinAt_comp {γ : ℝ → Rn n} {γ' : Rn n} {s : Set ℝ} {t b : ℝ}
    (hRep : T.RepresentsDifferential f (γ t) v) (hk : 0 < k)
    (hγ : HasDerivWithinAt γ γ' s t) (hAcc : AccPt t (𝓟 s)) (hAt : γ t ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] t, γ q ∈ A) (hComp : HasDerivWithinAt (f ∘ γ) b s t) :
    dotProduct v γ' = b :=
  hAcc.uniqueDiffWithinAt.eq_deriv s (hRep.hasDerivWithinAt_comp hk hγ hAcc hAt hLocal) hComp

end RepresentsDifferential

/-- An ambient representative of the intrinsic differential is independent
of the choice of chart on the carrier. -/
theorem representsDifferential_iff (T : SmoothCellChart S k d A) (V : SmoothCellChart S l e A)
    (hk : 0 < k) (hl : 0 < l) {f : Rn n → ℝ} {x v : Rn n} (hx : x ∈ A) :
    T.RepresentsDifferential f x v ↔ V.RepresentsDifferential f x v :=
  ⟨fun h => h.restrict V hk hl Subset.rfl hx, fun h => h.restrict T hl hk Subset.rfl hx⟩

end LeanOMIN.SmoothCellChart
