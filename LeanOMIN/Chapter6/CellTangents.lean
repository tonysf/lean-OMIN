import LeanOMIN.Chapter6.SmoothCells
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.LinearAlgebra.Dimension.Constructions

open Filter Function Set
open scoped Topology

namespace LeanOMIN.SmoothCellChart

variable {S : OMinStructure} {k l d e n : ℕ} {A B : Set (Rn n)}

/-- The extended inverse of a free-coordinate chart is a continuous linear map. -/
noncomputable def coordLinearMap (T : SmoothCellChart S k d A) : Rn n →L[ℝ] Rn d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (T.coordinates i)

@[simp] theorem coordLinearMap_apply (T : SmoothCellChart S k d A) (x : Rn n) :
    T.coordLinearMap x = T.coord x := rfl

theorem hasFDerivAt_coord (T : SmoothCellChart S k d A) (x : Rn n) :
    HasFDerivAt T.coord T.coordLinearMap x :=
  T.coordLinearMap.hasFDerivAt

theorem hasFDerivAt_param (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) :
    HasFDerivAt T.param (fderiv ℝ T.param z) z := by
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk)
  exact ((T.contDiffOn_param.contDiffAt (T.isOpen_domain.mem_nhds hz)).differentiableAt hk').hasFDerivAt

/-- The chart differential has the coordinate projection as a left inverse. -/
theorem coordLinearMap_leftInverse_fderiv_param (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) :
    LeftInverse T.coordLinearMap (fderiv ℝ T.param z) := by
  have hDeriv := (T.hasFDerivAt_coord (T.param z)).comp z (T.hasFDerivAt_param hk hz)
  have hEq : id =ᶠ[𝓝 z] T.coord ∘ T.param := by
    filter_upwards [T.isOpen_domain.mem_nhds hz] with y hy
    exact (T.leftInvOn_coord hy).symm
  have hMap := (hDeriv.congr_of_eventuallyEq hEq).unique (hasFDerivAt_id z)
  intro u
  exact congrArg (fun L : Rn d →L[ℝ] Rn d => L u) hMap

/-- The tangent space represented by a chart is the range of its differential
at the model coordinate of the ambient point. -/
noncomputable def tangentSpace (T : SmoothCellChart S k d A) (x : Rn n) : Submodule ℝ (Rn n) :=
  LinearMap.range (fderiv ℝ T.param (T.coord x)).toLinearMap

/-- A differentiable map that lies locally in the carrier along its parameter
set has within-differential valued in the tangent space. -/
theorem hasFDerivWithinAt_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E → Rn n}
    {γ' : E →L[ℝ] Rn n} {s : Set E} {p : E} (hγ : HasFDerivWithinAt γ γ' s p)
    (hUnique : UniqueDiffWithinAt ℝ s p) (hAt : γ p ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] p, γ q ∈ A) (v : E) : γ' v ∈ T.tangentSpace (γ p) := by
  have hParam := T.hasFDerivAt_param hk (T.coord_mapsTo hAt)
  have hComp := hParam.comp_hasFDerivWithinAt p ((T.hasFDerivAt_coord (γ p)).comp_hasFDerivWithinAt p hγ)
  have hEq : γ =ᶠ[𝓝[s] p] T.param ∘ T.coord ∘ γ :=
    hLocal.mono fun _ hq => (T.rightInvOn_coord hq).symm
  have hValue : γ p = (T.param ∘ T.coord ∘ γ) p := (T.rightInvOn_coord hAt).symm
  have hMap := hUnique.eq (hComp.congr_of_eventuallyEq hEq hValue) hγ
  exact ⟨T.coordLinearMap (γ' v), congrArg (fun L : E →L[ℝ] Rn n => L v) hMap⟩

/-- A differentiable map that lies locally in the charted carrier has
differential valued in its tangent space. -/
theorem hasFDerivAt_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E → Rn n}
    {γ' : E →L[ℝ] Rn n} {p : E} (hγ : HasFDerivAt γ γ' p)
    (hLocal : ∀ᶠ q in 𝓝 p, γ q ∈ A) (v : E) : γ' v ∈ T.tangentSpace (γ p) :=
  T.hasFDerivWithinAt_mem_tangentSpace hk (s := univ) hγ.hasFDerivWithinAt
    uniqueDiffWithinAt_univ hLocal.self_of_nhds (by simpa only [nhdsWithin_univ] using hLocal) v

/-- The velocity of a curve is tangent if the curve stays in the carrier along
its parameter set near the point and the within-derivative is unique. -/
theorem hasDerivWithinAt_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {γ : ℝ → Rn n} {v : Rn n} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t)
    (hUnique : UniqueDiffWithinAt ℝ s t) (hAt : γ t ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] t, γ q ∈ A) : v ∈ T.tangentSpace (γ t) := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using
    T.hasFDerivWithinAt_mem_tangentSpace hk hγ.hasFDerivWithinAt hUnique hAt hLocal (1 : ℝ)

theorem hasDerivWithinAt_mem_tangentSpace_of_accPt (T : SmoothCellChart S k d A) (hk : 0 < k)
    {γ : ℝ → Rn n} {v : Rn n} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t)
    (hAcc : AccPt t (𝓟 s)) (hAt : γ t ∈ A)
    (hLocal : ∀ᶠ q in 𝓝[s] t, γ q ∈ A) : v ∈ T.tangentSpace (γ t) :=
  T.hasDerivWithinAt_mem_tangentSpace hk hγ hAcc.uniqueDiffWithinAt hAt hLocal

/-- The velocity of a differentiable curve locally in the carrier is tangent. -/
theorem hasDerivAt_mem_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {γ : ℝ → Rn n} {v : Rn n} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hLocal : ∀ᶠ s in 𝓝 t, γ s ∈ A) : v ∈ T.tangentSpace (γ t) := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using
    T.hasFDerivAt_mem_tangentSpace hk hγ.hasFDerivAt hLocal (1 : ℝ)

/-- Inclusion of charted carriers gives inclusion of their tangent spaces at
each point of the smaller carrier. The charts may have different dimensions. -/
theorem tangentSpace_mono (T : SmoothCellChart S k d A) (V : SmoothCellChart S l e B)
    (hk : 0 < k) (hl : 0 < l) (hBA : B ⊆ A) {x : Rn n} (hx : x ∈ B) :
    V.tangentSpace x ≤ T.tangentSpace x := by
  rintro _ ⟨w, rfl⟩
  have hz : V.coord x ∈ V.domain := V.coord_mapsTo hx
  have hLocal : ∀ᶠ z in 𝓝 (V.coord x), V.param z ∈ A := by
    filter_upwards [V.isOpen_domain.mem_nhds hz] with z hz'
    exact hBA (V.bijOn_param.mapsTo hz')
  have h := T.hasFDerivAt_mem_tangentSpace hk (V.hasFDerivAt_param hl hz) hLocal w
  rw [V.rightInvOn_coord hx] at h
  exact h

/-- The tangent space at a point of the carrier is independent of its chart. -/
theorem tangentSpace_eq (T : SmoothCellChart S k d A) (V : SmoothCellChart S l e A)
    (hk : 0 < k) (hl : 0 < l) {x : Rn n} (hx : x ∈ A) :
    T.tangentSpace x = V.tangentSpace x :=
  le_antisymm (V.tangentSpace_mono T hl hk Subset.rfl hx) (T.tangentSpace_mono V hk hl Subset.rfl hx)

/-- A charted carrier has its intrinsic dimension as tangent-space dimension. -/
theorem finrank_tangentSpace (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ A) : Module.finrank ℝ (T.tangentSpace x) = d := by
  have hInj := (T.coordLinearMap_leftInverse_fderiv_param hk (T.coord_mapsTo hx)).injective
  rw [tangentSpace, LinearMap.finrank_range_of_inj hInj, Module.finrank_fin_fun]

/-- The tangent vectors are precisely the velocities of differentiable curves
through the point that stay locally in the carrier. -/
theorem mem_tangentSpace_iff_exists_curve (T : SmoothCellChart S k d A) (hk : 0 < k)
    {x v : Rn n} (hx : x ∈ A) :
    v ∈ T.tangentSpace x ↔ ∃ γ : ℝ → Rn n, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ A := by
  constructor
  · rintro ⟨w, rfl⟩
    let line : ℝ → Rn d := fun t => T.coord x + t • w
    have hLine : HasDerivAt line w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (T.coord x)
    have hAt : line 0 = T.coord x := by simp [line]
    have hz : T.coord x ∈ T.domain := T.coord_mapsTo hx
    have hDeriv := (T.hasFDerivAt_param hk hz).comp_hasDerivAt_of_eq 0 hLine hAt.symm
    refine ⟨T.param ∘ line, ?_, hDeriv, ?_⟩
    · rw [Function.comp_apply, hAt, T.rightInvOn_coord hx]
    · have hU : T.domain ∈ 𝓝 (line 0) := hAt.symm ▸ T.isOpen_domain.mem_nhds hz
      have hLocal : ∀ᶠ t in 𝓝 0, line t ∈ T.domain := hLine.continuousAt.eventually_mem hU
      exact hLocal.mono fun _ ht => T.bijOn_param.mapsTo ht
  · rintro ⟨γ, rfl, hDeriv, hLocal⟩
    exact T.hasDerivAt_mem_tangentSpace hk hDeriv hLocal

end LeanOMIN.SmoothCellChart

namespace LeanOMIN.IsSmoothCylindricalCell

variable {S : OMinStructure} {k n : ℕ} {C : CellOf S.Definable n}

/-- For a smooth cylindrical cell the tangent space can be defined using any
smooth chart supplied by its smoothness proof. -/
noncomputable def tangentSpace (h : IsSmoothCylindricalCell S k C) (x : Rn n) : Submodule ℝ (Rn n) :=
  (Classical.choice h.exists_chart).tangentSpace x

theorem tangentSpace_eq_chart (h : IsSmoothCylindricalCell S k C) (hk : 0 < k)
    {l d : ℕ} (T : SmoothCellChart S l d C.carrier) (hl : 0 < l)
    {x : Rn n} (hx : x ∈ C.carrier) : h.tangentSpace x = T.tangentSpace x :=
  (Classical.choice h.exists_chart).tangentSpace_eq T hk hl hx

theorem finrank_tangentSpace (h : IsSmoothCylindricalCell S k C) (hk : 0 < k)
    {x : Rn n} (hx : x ∈ C.carrier) : Module.finrank ℝ (h.tangentSpace x) = C.shape.dim :=
  (Classical.choice h.exists_chart).finrank_tangentSpace hk hx

end LeanOMIN.IsSmoothCylindricalCell
