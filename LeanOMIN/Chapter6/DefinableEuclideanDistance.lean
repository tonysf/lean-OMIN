import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter6.DefinableSquareRoot
import LeanOMIN.Chapter6.NearestPointProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Function
open scoped Topology

namespace LeanOMIN

/-- Euclidean distance to a set in the product-coordinate realization of `Rn`. -/
noncomputable def euclideanDistanceTo {n : ℕ} (A : Set (Rn n)) (x : Rn n) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 '' A)

theorem squaredEuclideanDistance_eq_dist_sq {n : ℕ} (x y : Rn n) :
    squaredEuclideanDistance x y =
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [squaredEuclideanDistance, dotProduct, Real.dist_eq, pow_two]

theorem euclideanDistanceTo_nonnegative {n : ℕ} (A : Set (Rn n)) (x : Rn n) :
    0 ≤ euclideanDistanceTo A x := Metric.infDist_nonneg

theorem euclideanDistanceTo_closure {n : ℕ} (A : Set (Rn n)) (x : Rn n) :
    euclideanDistanceTo (closure A) x = euclideanDistanceTo A x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph
  change Metric.infDist (e x) (e '' closure A) = Metric.infDist (e x) (e '' A)
  rw [← e.isClosedEmbedding.closure_image_eq, Metric.infDist_closure]

theorem continuous_euclideanDistanceTo {n : ℕ} (A : Set (Rn n)) :
    Continuous (euclideanDistanceTo A) :=
  (Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

theorem euclideanDistanceTo_pos_iff_notMem_closure {n : ℕ} {A : Set (Rn n)}
    (hA : A.Nonempty) (x : Rn n) :
    0 < euclideanDistanceTo A x ↔ x ∉ closure A := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph
  change 0 < Metric.infDist (e x) (e '' A) ↔ x ∉ closure A
  rw [← Metric.infDist_pos_iff_notMem_closure (hA.image e), e.isClosedEmbedding.closure_image_eq]
  simp

theorem euclideanDistanceTo_eq_zero_of_mem {n : ℕ} {A : Set (Rn n)} {x : Rn n}
    (hx : x ∈ A) : euclideanDistanceTo A x = 0 :=
  Metric.infDist_zero_of_mem (mem_image_of_mem _ hx)

theorem euclideanDistanceTo_sq_eq_of_isMinOn {n : ℕ} {A : Set (Rn n)} {x q : Rn n}
    (hq : q ∈ A) (hMin : IsMinOn (squaredEuclideanDistance x) A q) :
    euclideanDistanceTo A x ^ 2 = squaredEuclideanDistance x q := by
  let e : Rn n → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have hDist : Metric.infDist (e x) (e '' A) = dist (e x) (e q) := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem (mem_image_of_mem e hq))
    apply (Metric.le_infDist ⟨e q, mem_image_of_mem e hq⟩).mpr
    rintro _ ⟨z, hz, rfl⟩
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simpa only [squaredEuclideanDistance_eq_dist_sq] using hMin hz
  rw [squaredEuclideanDistance_eq_dist_sq]
  change Metric.infDist (e x) (e '' A) ^ 2 = dist (e x) (e q) ^ 2
  rw [hDist]

namespace OMinStructure

/-- The relation of all Euclidean nearest points in a definable set is definable. -/
theorem definable_euclideanNearestPoints (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) :
    DefinableSetOf S.Definable {p : Rn n × Rn n |
      p.2 ∈ A ∧ IsMinOn (squaredEuclideanDistance p.1) A p.2} := by
  let Y := (univ : Set (Rn n)) ×ˢ A
  let X := Y ×ˢ A
  have hY : DefinableSetOf S.Definable Y := S.definable_prod S.definable_univ hA
  have hX : DefinableSetOf S.Definable X := S.definable_prod hY hA
  have hx : S.DefinableMap X (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb n)) hX
  have hy : S.DefinableMap X (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb n)) hX
  have hz : S.DefinableMap X Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n)) hX
  have hBad := S.definable_lt_of_definableMaps (definableMap_squaredEuclideanDistance hX hx hz)
    (definableMap_squaredEuclideanDistance hX hx hy)
  have hExists := S.definable_existsLast (P := fun (p : Rn n × Rn n) q => (p, q) ∈ X ∧
    squaredEuclideanDistance p.1 q < squaredEuclideanDistance p.1 p.2) hBad
  change S.Definable (encodeSet (Rn n × Rn n) _)
  convert S.definable_inter hY (S.definable_compl hExists) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn n × Rn n)).symm z
  change (p.2 ∈ A ∧ ∀ q ∈ A, squaredEuclideanDistance p.1 p.2 ≤ squaredEuclideanDistance p.1 q) ↔
    p ∈ Y ∧ ¬ ∃ q, (p, q) ∈ X ∧ squaredEuclideanDistance p.1 q < squaredEuclideanDistance p.1 p.2
  simp only [X, Y, mem_prod, mem_univ, true_and, not_exists, not_and, not_lt]
  exact and_congr_right (fun hp => by simp only [hp, true_and])

/-- A nonempty closed definable set admits a global definable selection
of Euclidean nearest points. -/
theorem exists_definable_nearestPointSelection (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hClosed : IsClosed A) (hNe : A.Nonempty) :
    ∃ p : Rn n → Rn n, S.DefinableMap univ p ∧
      ∀ x, p x ∈ A ∧ IsMinOn (squaredEuclideanDistance x) A (p x) := by
  obtain ⟨p, hp, hRel⟩ := S.definableChoiceOn (A := (univ : Set (Rn n))) S.definable_univ
    (S.definable_euclideanNearestPoints hA) (fun x _ => by
      obtain ⟨q, hq, hMin⟩ := exists_isMinOn_squaredEuclideanDistance_of_isClosed hClosed hNe x
      exact ⟨q, hq, hMin⟩)
  exact ⟨p, hp, fun x => hRel x (mem_univ _)⟩

/-- Euclidean distance to any definable set is a definable function.
For the empty set it follows the convention of `Metric.infDist`. -/
theorem definable_euclideanDistanceTo (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) : S.DefinableMap univ (euclideanDistanceTo A) := by
  rcases A.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty]
    have hZero : euclideanDistanceTo (∅ : Set (Rn n)) = fun _ => 0 := by
      funext x
      simp only [euclideanDistanceTo, image_empty, Metric.infDist_empty]
    rw [hZero]
    exact S.definable_const (univ : Set (Rn n)) (0 : ℝ) S.definable_univ
  obtain ⟨p, hp, hMin⟩ := S.exists_definable_nearestPointSelection
    (S.definableClosure hA) isClosed_closure hNe.closure
  have hId : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hD : DefinableSetOf S.Definable (univ : Set (Rn n)) := S.definable_univ
  have hDist := definableMap_squaredEuclideanDistance hD hId hp
  have hReal := S.definable_comp hDist S.definableMap_sqrtOn_nonnegative
    (fun x _ => show 0 ≤ squaredEuclideanDistance x (p x) from dotProduct_self_nonnegative _)
  convert hReal using 1
  funext x
  have hE := euclideanDistanceTo_sq_eq_of_isMinOn (hMin x).1 (hMin x).2
  rw [euclideanDistanceTo_closure] at hE
  change euclideanDistanceTo A x = Real.sqrt (squaredEuclideanDistance x (p x))
  rw [← hE, Real.sqrt_sq (euclideanDistanceTo_nonnegative A x)]

end OMinStructure

namespace IsDefinableSmoothManifold

/-- In a definable neighborhood of a manifold of order at least two,
squared Euclidean distance is smooth to the same order as the manifold.
The ordinary distance has the same smoothness off the manifold. -/
theorem exists_definable_nearestPointProjection_with_smooth_distance
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (hM : IsDefinableSmoothManifold S k d A) (hk : 1 < k) :
    ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
      ∃ p : Rn n → Rn n, S.DefinableMap Ω p ∧ ContDiffOn ℝ (k - 1 : ℕ) p Ω ∧
        MapsTo p Ω A ∧ EqOn p id A ∧
        (∀ x ∈ Ω, IsMinOn (squaredEuclideanDistance x) (closure A) (p x) ∧
          ∀ q ∈ closure A, squaredEuclideanDistance x q = squaredEuclideanDistance x (p x) → q = p x) ∧
        ContDiffOn ℝ k (fun x => euclideanDistanceTo A x ^ 2) Ω ∧
        ContDiffOn ℝ k (euclideanDistanceTo A) (Ω \ A) ∧
        ∀ x ∈ Ω, HasFDerivAt (fun y => euclideanDistanceTo A y ^ 2)
          (coordinateLinearMap ((2 : ℝ) • (x - p x))) x := by
  obtain ⟨Ω, hΩDef, hΩ, hAΩ, p, hpDef, hp, hMap, hId, hStrict⟩ :=
    hM.exists_definable_nearestPointProjection hk
  have hMin (x : Rn n) (hx : x ∈ Ω) : IsMinOn (squaredEuclideanDistance x) (closure A) (p x) := by
    intro q hq
    change squaredEuclideanDistance x (p x) ≤ squaredEuclideanDistance x q
    rcases eq_or_ne q (p x) with rfl | hNe
    · exact le_rfl
    · exact (hStrict x hx q hq hNe).le
  have hMin' (x : Rn n) (hx : x ∈ Ω) : IsMinOn (squaredEuclideanDistance x) A (p x) :=
    fun _ hq => hMin x hx (subset_closure hq)
  have hE (x : Rn n) (hx : x ∈ Ω) :
      euclideanDistanceTo A x ^ 2 = squaredEuclideanDistance x (p x) := by
    rw [← euclideanDistanceTo_closure]
    exact euclideanDistanceTo_sq_eq_of_isMinOn (subset_closure (hMap hx)) (hMin x hx)
  have hCD := hM.contDiffOn_squaredEuclideanDistance_projection (by omega : 0 < k)
    (by omega : 0 < k - 1) hΩ hp hMap hMin'
  have hSq : ContDiffOn ℝ k (fun x => euclideanDistanceTo A x ^ 2) Ω := by
    have hOrder : k - 1 + 1 = k := by omega
    rw [hOrder] at hCD
    exact hCD.congr hE
  refine ⟨Ω, hΩDef, hΩ, hAΩ, p, hpDef, hp, hMap, hId, ?_, hSq, ?_, ?_⟩
  · intro x hx
    exact ⟨hMin x hx, fun q hq he => by
      by_contra hNe
      exact (hStrict x hx q hq hNe).ne he.symm⟩
  · have hNonzero (x : Rn n) (hx : x ∈ Ω \ A) : euclideanDistanceTo A x ^ 2 ≠ 0 := by
      intro hz
      have hN := norm_sq_le_dotProduct_self (x - p x)
      change ‖x - p x‖ ^ 2 ≤ squaredEuclideanDistance x (p x) at hN
      rw [← hE x hx.1, hz] at hN
      have hv : x - p x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x - p x)])
      exact hx.2 (by simpa only [← sub_eq_zero.mp hv] using hMap hx.1)
    exact ((hSq.mono diff_subset).sqrt hNonzero).congr
      (fun x _ => (Real.sqrt_sq (euclideanDistanceTo_nonnegative A x)).symm)
  · intro x hx
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
    have hDiff := ((hp.contDiffAt hNear).differentiableAt
      (by exact_mod_cast (show k - 1 ≠ 0 by omega))).hasFDerivAt
    exact (hM.hasFDerivAt_squaredEuclideanDistance_projection (by omega) hDiff
      (hNear.mono fun y hy => ⟨hMap hy, hMin' y hy⟩)).congr_of_eventuallyEq
      (hNear.mono hE)

end IsDefinableSmoothManifold

end LeanOMIN
