import LeanOMIN.Chapter2.NormalizeFibers
import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Ominimal.LinearAlgebra
import LeanOMIN.Chapter5.DefinableHomeomorph

open Set Function Topology

namespace LeanOMIN

/-- The open unit cube in the coordinate sup norm. -/
abbrev openUnitCube (n : ℕ) : Set (Rn n) := Metric.ball 0 1

/-- The closed unit cube in the coordinate sup norm. -/
abbrev closedUnitCube (n : ℕ) : Set (Rn n) := Metric.closedBall 0 1

theorem mem_openUnitCube_iff {n : ℕ} {x : Rn n} :
    x ∈ openUnitCube n ↔ ∀ i, x i ∈ Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one]
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt, mem_Ioo]

theorem openUnitCube_subset_closedUnitCube (n : ℕ) : openUnitCube n ⊆ closedUnitCube n :=
  Metric.ball_subset_closedBall

theorem OMinStructure.definable_openUnitCube (S : OMinStructure) (n : ℕ) : S.Definable (openUnitCube n) := by
  have h := S.definable_preimageOn (S.definableNorm n) (S.definableIio 1)
  simpa only [Metric.ball, dist_zero_right, mem_univ, true_and, mem_Iio] using h

theorem OMinStructure.definable_closedUnitCube (S : OMinStructure) (n : ℕ) : S.Definable (closedUnitCube n) := by
  have h := S.definable_preimageOn (S.definableNorm n) (S.definableIcc 0 1)
  simpa only [Metric.closedBall, dist_zero_right, mem_univ, true_and, mem_Icc, norm_nonneg] using h

/-- Apply the increasing real-line compression to every coordinate. -/
noncomputable def compressRn {n : ℕ} (x : Rn n) : Rn n := fun i => realToOpenUnitInterval (x i)

theorem isEmbedding_realToOpenUnitInterval : IsEmbedding realToOpenUnitInterval :=
  IsEmbedding.subtypeVal.comp realOpenUnitIntervalOrderIso.toHomeomorph.isEmbedding

theorem isEmbedding_compressRn (n : ℕ) : IsEmbedding (compressRn : Rn n → Rn n) :=
  IsEmbedding.piMap (fun _ : Fin n => isEmbedding_realToOpenUnitInterval)

theorem continuous_compressRn (n : ℕ) : Continuous (compressRn : Rn n → Rn n) :=
  (isEmbedding_compressRn n).continuous

theorem mapsTo_compressRn (n : ℕ) : MapsTo (compressRn : Rn n → Rn n) univ (openUnitCube n) :=
  fun x _ => mem_openUnitCube_iff.mpr (fun i => realToOpenUnitInterval_mem (x i))

theorem bijOn_compressRn (n : ℕ) : BijOn (compressRn : Rn n → Rn n) univ (openUnitCube n) := by
  refine ⟨mapsTo_compressRn n, (isEmbedding_compressRn n).injective.injOn, ?_⟩
  intro x hx
  let z (i : Fin n) : ℝ := realOpenUnitIntervalOrderIso.symm ⟨x i, mem_openUnitCube_iff.mp hx i⟩
  refine ⟨z, mem_univ _, funext ?_⟩
  intro i
  exact congrArg Subtype.val (realOpenUnitIntervalOrderIso.apply_symm_apply
    ⟨x i, mem_openUnitCube_iff.mp hx i⟩)

theorem OMinStructure.definable_compressRn (S : OMinStructure) (n : ℕ) :
    S.DefinableMap (univ : Set (Rn n)) compressRn := by
  apply S.definableMap_of_coordinateRn (show DefinableSetOf S.Definable (univ : Set (Rn n)) from S.definable_univ)
  intro i
  exact S.definable_comp (S.definableCoordinateEval i) S.definable_realToOpenUnitInterval (mapsTo_univ _ _)

/-- Coordinatewise compression gives a definable homeomorphism onto the open cube. -/
noncomputable def OMinStructure.compressionHomeomorph (S : OMinStructure) (n : ℕ) :
    DefinableHomeomorph S (univ : Set (Rn n)) (openUnitCube n) := by
  have hBij := bijOn_compressRn n
  refine DefinableHomeomorph.of_invFunOn hBij (S.definable_compressRn n)
    (S.definableMap_invFunOn (S.definable_compressRn n) hBij) (continuous_compressRn n).continuousOn ?_
  rw [continuousOn_iff_continuous_restrict]
  apply (isEmbedding_compressRn n).continuous_iff.mpr
  have he : compressRn ∘ (openUnitCube n).restrict (invFunOn compressRn univ) =
      (Subtype.val : openUnitCube n → Rn n) :=
    funext fun x => hBij.surjOn.rightInvOn_invFunOn x.property
  rw [he]
  exact continuous_subtype_val

end LeanOMIN
