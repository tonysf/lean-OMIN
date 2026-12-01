import LeanOMIN.Chapter5.TriangulatedParameterTriviality
import LeanOMIN.Chapter5.UnitCubeCoordinates

open Set Function

namespace LeanOMIN

/-- Replace the first coordinate and leave the fiber coordinates fixed. -/
def withLineParameter {n : ℕ} (t : ℝ) (z : Rn (1 + n)) : Rn (1 + n) := Function.update z 0 t

@[simp] theorem withLineParameter_first {n : ℕ} (t : ℝ) (z : Rn (1 + n)) :
    withLineParameter t z 0 = t := by simp [withLineParameter]

@[simp] theorem withLineParameter_of_ne {n : ℕ} (t : ℝ) (z : Rn (1 + n)) {i : Fin (1 + n)}
    (hi : i ≠ 0) : withLineParameter t z i = z i := by simp [withLineParameter, hi]

@[simp] theorem withLineParameter_self {n : ℕ} (z : Rn (1 + n)) : withLineParameter (z 0) z = z := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem withLineParameter_withLineParameter {n : ℕ} (r t : ℝ) (z : Rn (1 + n)) :
    withLineParameter r (withLineParameter t z) = withLineParameter r z := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

theorem compressRn_withLineParameter {n : ℕ} (t : ℝ) (z : Rn (1 + n)) :
    compressRn (withLineParameter t z) = withLineParameter (realToOpenUnitInterval t) (compressRn z) := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [compressRn]
  · simp [compressRn, hi]

private theorem continuousOn_withLineParameter {n : ℕ} {X : Type*} [TopologicalSpace X]
    {D : Set X} {r : X → ℝ} {z : X → Rn (1 + n)} (hr : ContinuousOn r D) (hz : ContinuousOn z D) :
    ContinuousOn (fun p => withLineParameter (r p) (z p)) D := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [withLineParameter_first] using hr
  · simpa only [withLineParameter_of_ne _ _ hi] using (continuousOn_pi.mp hz) i

private theorem definableMap_withLineParameter (S : OMinStructure) {n : ℕ} {X : Type} [RnEncoding X]
    {D : Set X} {r : X → ℝ} {z : X → Rn (1 + n)} (hD : DefinableSetOf S.Definable D)
    (hr : S.DefinableMap D r) (hz : S.DefinableMap D z) :
    S.DefinableMap D (fun p => withLineParameter (r p) (z p)) := by
  apply S.definableMap_of_coordinateRn hD
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [withLineParameter_first] using hr
  · simpa only [withLineParameter_of_ne _ _ hi] using S.definableMap_coordinate hz i

private theorem withLineParameter_mem_openUnitCube {n : ℕ} {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    {z : Rn (1 + n)} (hz : z ∈ openUnitCube (1 + n)) : withLineParameter r z ∈ openUnitCube (1 + n) := by
  apply mem_openUnitCube_iff.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [withLineParameter_first] using hr
  · simpa only [withLineParameter_of_ne _ _ hi] using mem_openUnitCube_iff.mp hz i

/-- Separate the parameter in a cube from its fiber, using the reference
section at height `r` as the fiber coordinates. -/
def OMinStructure.cubeSectionHomeomorph (S : OMinStructure) {n : ℕ} {J : Set ℝ}
    (hJ : DefinableSetOf S.Definable J) (hJU : J ⊆ Ioo (-1 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    DefinableHomeomorph S (lineParameterRestriction (openUnitCube (1 + n)) J)
      (lineParameterFiber (openUnitCube (1 + n)) r ×ˢ J) := by
  let U := openUnitCube (1 + n)
  let D := lineParameterRestriction U J
  let E := lineParameterFiber U r ×ˢ J
  have hU := S.definable_openUnitCube (1 + n)
  have hD : S.Definable D := S.definable_lineParameterRestriction hU hJ
  have hE : DefinableSetOf S.Definable E := S.definable_prod (S.definable_lineParameterFiber hU r) hJ
  have hId : S.DefinableMap D (id : Rn (1 + n) → Rn (1 + n)) :=
    S.definableMap_coordinateEmbedding (Embedding.refl _) hD
  have hFirst : S.DefinableMap D (fun z => z 0) :=
    S.definable_restrict (subset_univ D) hD (S.definableCoordinateEval 0)
  have hFst : S.DefinableMap E Prod.fst :=
    S.definable_restrict (subset_univ E) hE (S.definableMap_prod_fst (Rn (1 + n)) ℝ)
  have hSnd : S.DefinableMap E Prod.snd :=
    S.definable_restrict (subset_univ E) hE (S.definableMap_prod_snd (Rn (1 + n)) ℝ)
  refine ⟨fun z => (withLineParameter r z, z 0), fun p => withLineParameter p.2 p.1,
    ?_, ?_, ?_, S.definableMap_prodMk
      (definableMap_withLineParameter S hD (S.definable_const D r hD) hId) hFirst,
    definableMap_withLineParameter S hE hSnd hFst,
    (continuousOn_withLineParameter continuousOn_const continuousOn_id).prodMk (continuous_apply 0).continuousOn,
    continuousOn_withLineParameter continuous_snd.continuousOn continuous_fst.continuousOn⟩
  · intro z hz
    exact ⟨⟨withLineParameter_mem_openUnitCube hr hz.1,
      mem_singleton_iff.mpr (withLineParameter_first r z)⟩, hz.2⟩
  · intro p hp
    refine ⟨withLineParameter_mem_openUnitCube (hJU hp.2) hp.1.1, ?_⟩
    change withLineParameter p.2 p.1 0 ∈ J
    simpa only [withLineParameter_first] using hp.2
  · constructor
    · intro z hz
      simp
    · intro p hp
      have he : p.1 0 = r := mem_singleton_iff.mp hp.1.2
      refine Prod.ext ?_ (withLineParameter_first p.2 p.1)
      change withLineParameter r (withLineParameter p.2 p.1) = p.1
      rw [withLineParameter_withLineParameter, ← he, withLineParameter_self]

end LeanOMIN
