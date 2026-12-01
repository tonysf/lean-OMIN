import LeanOMIN.Chapter6.DefinableTangents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Set Function

namespace LeanOMIN

noncomputable section

private theorem continuousLinearMap_eq_of_columns {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L M : Rn m →L[ℝ] E}
    (h : ∀ i, L (Pi.single i (1 : ℝ)) = M (Pi.single i (1 : ℝ))) : L = M := by
  rw [← coordinateLinearMap_reconstruct L, ← coordinateLinearMap_reconstruct M]
  exact congrArg coordinateLinearMap (funext h)

/-- Transpose of a continuous linear map in the real coordinate spaces. -/
def coordinateAdjoint {m n : ℕ} (L : Rn m →L[ℝ] Rn n) : Rn n →L[ℝ] Rn m :=
  ContinuousLinearMap.pi fun i => coordinateLinearMap (L (Pi.single i (1 : ℝ)))

theorem coordinateAdjoint_apply {m n : ℕ} (L : Rn m →L[ℝ] Rn n) (v : Rn n) (i : Fin m) :
    coordinateAdjoint L v i = dotProduct (L (Pi.single i (1 : ℝ))) v :=
  coordinateLinearMap_eq_dotProduct _ _

theorem coordinateAdjoint_dotProduct {m n : ℕ} (L : Rn m →L[ℝ] Rn n) (v : Rn n) (u : Rn m) :
    dotProduct (coordinateAdjoint L v) u = dotProduct v (L u) := by
  let M := (coordinateLinearMap v).comp L
  have he : coordinateAdjoint L v = fun i => M (Pi.single i (1 : ℝ)) := by
    funext i
    rw [coordinateAdjoint_apply]
    change dotProduct (L (Pi.single i (1 : ℝ))) v = coordinateLinearMap v (L (Pi.single i (1 : ℝ)))
    rw [coordinateLinearMap_eq_dotProduct, dotProduct_comm]
  rw [← coordinateLinearMap_eq_dotProduct, he, coordinateLinearMap_reconstruct]
  exact coordinateLinearMap_eq_dotProduct _ _

/-- Transposition is a continuous linear operation on these finite-dimensional spaces. -/
def coordinateAdjointLinearMap (m n : ℕ) :
    (Rn m →L[ℝ] Rn n) →L[ℝ] (Rn n →L[ℝ] Rn m) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordinateAdjoint
      map_add' := by
        intro L M
        ext v i
        simp only [coordinateAdjoint_apply, ContinuousLinearMap.add_apply, Pi.add_apply, add_dotProduct]
      map_smul' := by
        intro c L
        ext v i
        simp only [RingHom.id_apply, coordinateAdjoint_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply,
          smul_dotProduct] }

@[simp] theorem coordinateAdjointLinearMap_apply {m n : ℕ} (L : Rn m →L[ℝ] Rn n) :
    coordinateAdjointLinearMap m n L = coordinateAdjoint L := rfl

/-- Composing a definable map with a fixed continuous linear map is definable. -/
theorem OMinStructure.definableMap_continuousLinearMap_comp {S : OMinStructure} {α : Type} [RnEncoding α]
    {m n : ℕ} {U : Set α} (hU : DefinableSetOf S.Definable U) {f : α → Rn m}
    (hf : S.DefinableMap U f) (L : Rn m →L[ℝ] Rn n) : S.DefinableMap U (fun x => L (f x)) := by
  apply OMinStructure.definableMap_of_coordinateRn hU
  intro i
  let g : Rn m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  let a : Rn m := fun j => g (Pi.single j (1 : ℝ))
  have ha := S.definable_const U a hU
  have hDot := OMinStructure.definableMap_dotProduct hU ha hf
  have he : (fun x => dotProduct a (f x)) = (fun x => (L (f x)) i) := by
    funext x
    rw [← coordinateLinearMap_eq_dotProduct, show coordinateLinearMap a = g from coordinateLinearMap_reconstruct g]
    rfl
  rwa [he] at hDot

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Lift model vectors to the ambient space by extending the free coordinates by zero. -/
def freeCoordinateLift (T : SmoothCellChart S k d A) : Rn d →L[ℝ] Rn n :=
  coordinateLinearMap fun i => (Pi.single (T.coordinates i) (1 : ℝ) : Rn n)

theorem freeCoordinateLift_single (T : SmoothCellChart S k d A) (i : Fin d) :
    T.freeCoordinateLift (Pi.single i (1 : ℝ)) = Pi.single (T.coordinates i) (1 : ℝ) :=
  coordinateLinearMap_single _ _

theorem coordLinearMap_leftInverse_freeCoordinateLift (T : SmoothCellChart S k d A) :
    LeftInverse T.coordLinearMap T.freeCoordinateLift := by
  have he : T.coordLinearMap.comp T.freeCoordinateLift = ContinuousLinearMap.id ℝ (Rn d) := by
    apply continuousLinearMap_eq_of_columns
    intro i
    rw [ContinuousLinearMap.comp_apply, T.freeCoordinateLift_single]
    funext j
    change (Pi.single (T.coordinates i) (1 : ℝ) : Rn n) (T.coordinates j) =
      (Pi.single i (1 : ℝ) : Rn d) j
    by_cases hj : j = i
    · subst j
      simp
    · have hje : T.coordinates j ≠ T.coordinates i := fun h => hj (T.coordinates.injective h)
      rw [Pi.single_eq_of_ne hje, Pi.single_eq_of_ne hj]
  intro u
  exact congrArg (fun L : Rn d →L[ℝ] Rn d => L u) he

theorem dotProduct_freeCoordinateLift (T : SmoothCellChart S k d A) (u : Rn d) (v : Rn n) :
    dotProduct (T.freeCoordinateLift u) v = dotProduct u (T.coordLinearMap v) := by
  have he : (coordinateLinearMap v).comp T.freeCoordinateLift = coordinateLinearMap (T.coordLinearMap v) := by
    apply continuousLinearMap_eq_of_columns
    intro i
    rw [ContinuousLinearMap.comp_apply, T.freeCoordinateLift_single, coordinateLinearMap_single,
      coordinateLinearMap_single]
    rfl
  rw [dotProduct_comm (T.freeCoordinateLift u), ← coordinateLinearMap_eq_dotProduct,
    dotProduct_comm u, ← coordinateLinearMap_eq_dotProduct]
  exact congrArg (fun L : Rn d →L[ℝ] ℝ => L u) he

/-- The complementary coordinate directions before normal correction. -/
def normalModel (T : SmoothCellChart S k d A) : Submodule ℝ (Rn n) :=
  LinearMap.ker T.coordLinearMap.toLinearMap

/-- Project onto the fixed model for the normal directions along the free coordinates. -/
def normalModelProjection (T : SmoothCellChart S k d A) : Rn n →L[ℝ] Rn n :=
  ContinuousLinearMap.id ℝ _ - T.freeCoordinateLift.comp T.coordLinearMap

theorem normalModelProjection_mem (T : SmoothCellChart S k d A) (v : Rn n) :
    T.normalModelProjection v ∈ T.normalModel := by
  change T.coordLinearMap (v - T.freeCoordinateLift (T.coordLinearMap v)) = 0
  rw [map_sub, T.coordLinearMap_leftInverse_freeCoordinateLift (T.coordLinearMap v), sub_self]

theorem normalModelProjection_eq_self (T : SmoothCellChart S k d A) {v : Rn n}
    (hv : v ∈ T.normalModel) : T.normalModelProjection v = v := by
  change T.coordLinearMap v = 0 at hv
  change v - T.freeCoordinateLift (T.coordLinearMap v) = v
  rw [hv, map_zero, sub_zero]

theorem normalModelProjection_freeCoordinateLift (T : SmoothCellChart S k d A) (u : Rn d) :
    T.normalModelProjection (T.freeCoordinateLift u) = 0 := by
  change T.freeCoordinateLift u - T.freeCoordinateLift (T.coordLinearMap (T.freeCoordinateLift u)) = 0
  rw [T.coordLinearMap_leftInverse_freeCoordinateLift u, sub_self]

/-- Correct complementary vectors in the free coordinates to make them normal. -/
def normalFrame (T : SmoothCellChart S k d A) (z : Rn d) : Rn n →L[ℝ] Rn n :=
  ContinuousLinearMap.id ℝ _ - T.freeCoordinateLift.comp (coordinateAdjoint (fderiv ℝ T.param z))

theorem dotProduct_normalFrame_fderiv (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) (v : Rn n) (u : Rn d) :
    dotProduct (T.normalFrame z v) (fderiv ℝ T.param z u) = 0 := by
  let D := fderiv ℝ T.param z
  change dotProduct (v - T.freeCoordinateLift (coordinateAdjoint D v)) (D u) = 0
  rw [sub_dotProduct, T.dotProduct_freeCoordinateLift,
    T.coordLinearMap_leftInverse_fderiv_param hk hz u, coordinateAdjoint_dotProduct, sub_self]

theorem normalModelProjection_normalFrame (T : SmoothCellChart S k d A) (z : Rn d)
    {v : Rn n} (hv : v ∈ T.normalModel) : T.normalModelProjection (T.normalFrame z v) = v := by
  change T.normalModelProjection (v - T.freeCoordinateLift (coordinateAdjoint (fderiv ℝ T.param z) v)) = v
  rw [map_sub, T.normalModelProjection_eq_self hv, T.normalModelProjection_freeCoordinateLift, sub_zero]

theorem coordinateAdjoint_fderiv_freeCoordinateLift (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) (u : Rn d) :
    coordinateAdjoint (fderiv ℝ T.param z) (T.freeCoordinateLift u) = u := by
  funext i
  rw [coordinateAdjoint_apply, dotProduct_comm, T.dotProduct_freeCoordinateLift,
    T.coordLinearMap_leftInverse_fderiv_param hk hz _, ← coordinateLinearMap_eq_dotProduct,
    coordinateLinearMap_single]

theorem normalFrame_normalModelProjection_of_orthogonal (T : SmoothCellChart S k d A) (hk : 0 < k)
    {z : Rn d} (hz : z ∈ T.domain) {v : Rn n}
    (hv : ∀ u, dotProduct v (fderiv ℝ T.param z u) = 0) :
    T.normalFrame z (T.normalModelProjection v) = v := by
  let D := fderiv ℝ T.param z
  have hZero : coordinateAdjoint D v = 0 := by
    funext i
    rw [coordinateAdjoint_apply, dotProduct_comm]
    exact hv _
  change v - T.freeCoordinateLift (T.coordLinearMap v) -
    T.freeCoordinateLift (coordinateAdjoint D (v - T.freeCoordinateLift (T.coordLinearMap v))) = v
  rw [map_sub (coordinateAdjoint D), hZero, T.coordinateAdjoint_fderiv_freeCoordinateLift hk hz,
    zero_sub, map_neg, sub_neg_eq_add, sub_add_cancel]

/-- Normal bundle coordinates use the model point and a complementary vector. -/
def normalDomain (T : SmoothCellChart S k d A) : Set (Rn d × Rn n) :=
  T.domain ×ˢ (T.normalModel : Set (Rn n))

def normalParam (T : SmoothCellChart S k d A) (p : Rn d × Rn n) : Rn n × Rn n :=
  (T.param p.1, T.normalFrame p.1 p.2)

def normalCoord (T : SmoothCellChart S k d A) (p : Rn n × Rn n) : Rn d × Rn n :=
  (T.coord p.1, T.normalModelProjection p.2)

theorem normalCoord_mapsTo (T : SmoothCellChart S k d A) : MapsTo T.normalCoord T.normalBundle T.normalDomain :=
  fun _ hp => ⟨T.coord_mapsTo hp.1, T.normalModelProjection_mem _⟩

theorem normalParam_mapsTo (T : SmoothCellChart S k d A) (hk : 0 < k) :
    MapsTo T.normalParam T.normalDomain T.normalBundle := by
  intro p hp
  refine ⟨T.bijOn_param.mapsTo hp.1, ?_⟩
  rintro _ ⟨u, rfl⟩
  change dotProduct (T.normalFrame p.1 p.2) (fderiv ℝ T.param (T.coord (T.param p.1)) u) = 0
  rw [show T.coord (T.param p.1) = p.1 from T.leftInvOn_coord hp.1]
  exact T.dotProduct_normalFrame_fderiv hk hp.1 p.2 u

theorem leftInvOn_normalCoord (T : SmoothCellChart S k d A) :
    LeftInvOn T.normalCoord T.normalParam T.normalDomain := by
  intro p hp
  exact Prod.ext (T.leftInvOn_coord hp.1) (T.normalModelProjection_normalFrame _ hp.2)

theorem rightInvOn_normalCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    RightInvOn T.normalCoord T.normalParam T.normalBundle := by
  intro p hp
  refine Prod.ext (T.rightInvOn_coord hp.1) ?_
  apply T.normalFrame_normalModelProjection_of_orthogonal hk (T.coord_mapsTo hp.1)
  intro u
  exact hp.2 _ ⟨u, rfl⟩

/-- Free-coordinate normal correction parametrizes the entire normal bundle. -/
theorem bijOn_normalParam (T : SmoothCellChart S k d A) (hk : 0 < k) :
    BijOn T.normalParam T.normalDomain T.normalBundle :=
  ⟨T.normalParam_mapsTo hk, T.leftInvOn_normalCoord.injOn,
    fun _ hp => ⟨T.normalCoord _, T.normalCoord_mapsTo hp, T.rightInvOn_normalCoord hk hp⟩⟩

theorem definable_normalModel (T : SmoothCellChart S k d A) : S.Definable (T.normalModel : Set (Rn n)) := by
  simpa only [normalModel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, coordLinearMap_apply,
    mem_univ, true_and, mem_singleton_iff] using
    S.definable_preimageOn (T.definable_coord (S.definable_univ (n := n))) (S.definable_singleton (0 : Rn d))

theorem definable_normalDomain (T : SmoothCellChart S k d A) : DefinableSetOf S.Definable T.normalDomain :=
  S.definable_prod T.definable_domain T.definable_normalModel

theorem definableMap_normalCoord (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap T.normalBundle T.normalCoord := by
  have hB := T.definable_normalBundle hk
  have hfst : S.DefinableMap T.normalBundle (fun p => T.coord p.1) :=
    S.definableMap_coordinateEmbedding (T.coordinates.trans (Fin.castAddEmb n)) hB
  have hsnd : S.DefinableMap T.normalBundle Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hB
  exact S.definableMap_prodMk hfst
    (OMinStructure.definableMap_continuousLinearMap_comp hB hsnd T.normalModelProjection)

theorem definableMap_normalParam (T : SmoothCellChart S k d A) (hk : 0 < k) :
    S.DefinableMap T.normalDomain T.normalParam := by
  have hD := T.definable_normalDomain
  have hfst : S.DefinableMap T.normalDomain Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hD
  have hsnd : S.DefinableMap T.normalDomain Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb d) hD
  have hBase := S.definable_comp hfst T.definable_param (fun _ hp => hp.1)
  have hAdj : S.DefinableMap T.normalDomain (fun p => coordinateAdjoint (fderiv ℝ T.param p.1) p.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hD
    intro i
    have hCol := S.definable_comp hfst (T.definableMap_paramDifferential_column hk i) (fun _ hp => hp.1)
    simpa only [coordinateAdjoint_apply, Function.comp_apply] using OMinStructure.definableMap_dotProduct hD hCol hsnd
  have hLift := OMinStructure.definableMap_continuousLinearMap_comp hD hAdj T.freeCoordinateLift
  have hVector : S.DefinableMap T.normalDomain (fun p => T.normalFrame p.1 p.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hD
    intro i
    exact OMinStructure.definableMap_sub (S.definableMap_coordinate hsnd i) (S.definableMap_coordinate hLift i)
  exact S.definableMap_prodMk hBase hVector

theorem contDiffOn_normalFrame (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.normalFrame T.domain := by
  have hr' : (r : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
  have hD := T.contDiffOn_param.fderiv_of_isOpen T.isOpen_domain hr'
  have hAdj : ContDiffOn ℝ r (fun z => coordinateAdjoint (fderiv ℝ T.param z)) T.domain := by
    simpa only [Function.comp_apply, coordinateAdjointLinearMap_apply] using
      (coordinateAdjointLinearMap d n).contDiff.comp_contDiffOn hD
  exact contDiffOn_const.sub (contDiffOn_const.clm_comp hAdj)

theorem contDiffOn_normalParam (T : SmoothCellChart S k d A) {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r T.normalParam (T.domain ×ˢ (univ : Set (Rn n))) := by
  have hr' : (r : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.le_of_succ_le hr
  have hBase : ContDiffOn ℝ r (fun p : Rn d × Rn n => T.param p.1) (T.domain ×ˢ univ) :=
    (T.contDiffOn_param.of_le hr').comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hFrame : ContDiffOn ℝ r (fun p : Rn d × Rn n => T.normalFrame p.1) (T.domain ×ˢ univ) :=
    (T.contDiffOn_normalFrame hr).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact hBase.prodMk (hFrame.clm_apply contDiff_snd.contDiffOn)

theorem contDiff_normalCoord (T : SmoothCellChart S k d A) (r : ℕ) : ContDiff ℝ r T.normalCoord :=
  (T.coordLinearMap.contDiff.comp contDiff_fst).prodMk (T.normalModelProjection.contDiff.comp contDiff_snd)

/-- The definable normal bundle parametrization and its linear inverse form a homeomorphism. -/
def normalHomeomorph (T : SmoothCellChart S k d A) (hk : 0 < k) : T.normalDomain ≃ₜ T.normalBundle where
  toFun p := ⟨T.normalParam p, T.normalParam_mapsTo hk p.property⟩
  invFun p := ⟨T.normalCoord p, T.normalCoord_mapsTo p.property⟩
  left_inv p := Subtype.ext (T.leftInvOn_normalCoord p.property)
  right_inv p := Subtype.ext (T.rightInvOn_normalCoord hk p.property)
  continuous_toFun := (continuousOn_iff_continuous_restrict.mp
    ((T.contDiffOn_normalParam (r := 0) hk).mono (prod_mono_right (subset_univ _))).continuousOn).subtype_mk _
  continuous_invFun := ((T.contDiff_normalCoord 0).continuous.comp continuous_subtype_val).subtype_mk _

end SmoothCellChart

end

end LeanOMIN
