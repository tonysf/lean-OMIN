import LeanOMIN.Chapter6.ManifoldTubularNeighborhood
import LeanOMIN.Chapter6.RetractionDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- Euclidean squared distance in the product-coordinate realization of `Rn`. -/
def squaredEuclideanDistance {n : ℕ} (x y : Rn n) : ℝ :=
  dotProduct (x - y) (x - y)

theorem continuous_squaredEuclideanDistance_right {n : ℕ} (x : Rn n) :
    Continuous (squaredEuclideanDistance x) :=
  (contDiff_dotProduct_self 0).continuous.comp (continuous_const.sub continuous_id)

namespace OMinStructure

variable {S : OMinStructure} {α : Type} [RnEncoding α] {D : Set α} {n : ℕ}

theorem definableMap_squaredEuclideanDistance (hD : DefinableSetOf S.Definable D)
    {f g : α → Rn n} (hf : S.DefinableMap D f) (hg : S.DefinableMap D g) :
    S.DefinableMap D (fun z => squaredEuclideanDistance (f z) (g z)) := by
  have hSub : S.DefinableMap D (fun z => f z - g z) := by
    apply definableMap_of_coordinateRn hD
    exact fun i => definableMap_sub (S.definableMap_coordinate hf i) (S.definableMap_coordinate hg i)
  exact definableMap_dotProduct hD hSub hSub

/-- Strict least-squares optimality against every competitor in a definable
set is a definable condition. -/
theorem definable_strictNearestLocus (S : OMinStructure) {n : ℕ} {A Ω : Set (Rn n)}
    {p : Rn n → Rn n} (hA : S.Definable A) (hΩ : S.Definable Ω) (hp : S.DefinableMap Ω p) :
    S.Definable {x ∈ Ω | ∀ q ∈ A, q ≠ p x →
      squaredEuclideanDistance x (p x) < squaredEuclideanDistance x q} := by
  let X := Ω ×ˢ A
  have hX : DefinableSetOf S.Definable X := S.definable_prod hΩ hA
  have hf : S.DefinableMap X Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hX
  have hs : S.DefinableMap X Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hX
  have hP := S.definable_comp hf hp (fun _ hz => hz.1)
  have hEq := S.definable_eq_of_definableMaps (definableMap_dist hs hP) (S.definable_const X 0 hX)
  have hLt := S.definable_lt_of_definableMaps (definableMap_squaredEuclideanDistance hX hf hP)
    (definableMap_squaredEuclideanDistance hX hf hs)
  let Bad (x q : Rn n) := (x, q) ∈ X ∧ q ≠ p x ∧
    ¬ squaredEuclideanDistance x (p x) < squaredEuclideanDistance x q
  have hBad : DefinableSetOf S.Definable {z : Rn n × Rn n | Bad z.1 z.2} := by
    change S.Definable (encodeSet (Rn n × Rn n) {z | Bad z.1 z.2})
    convert S.definable_inter hX (S.definable_inter (S.definable_compl hEq) (S.definable_compl hLt)) using 1
    ext z
    let a := (RnEncoding.equiv (α := Rn n × Rn n)).symm z
    change (a ∈ X ∧ a.2 ≠ p a.1 ∧
      ¬ squaredEuclideanDistance a.1 (p a.1) < squaredEuclideanDistance a.1 a.2) ↔
      a ∈ X ∧ ¬ (a ∈ X ∧ dist a.2 (p a.1) = 0) ∧
        ¬ (a ∈ X ∧ squaredEuclideanDistance a.1 (p a.1) < squaredEuclideanDistance a.1 a.2)
    exact and_congr_right (fun hz => by simp only [hz, true_and, dist_eq_zero])
  have hE := S.definable_existsLast hBad
  convert S.definable_inter hΩ (S.definable_compl hE) using 1
  ext x
  change (x ∈ Ω ∧ ∀ q ∈ A, q ≠ p x →
    squaredEuclideanDistance x (p x) < squaredEuclideanDistance x q) ↔ x ∈ Ω ∧ ¬ ∃ q, Bad x q
  exact and_congr_right (fun hx => by
    simp only [Bad, X, mem_prod, hx, true_and, not_exists, not_and, not_not])

end OMinStructure

private theorem dotProduct_self_le_card_mul_sq_norm {n : ℕ} (v : Rn n) :
    dotProduct v v ≤ (n : ℝ) * ‖v‖ ^ 2 := by
  unfold dotProduct
  calc
    (∑ i, v i * v i) ≤ ∑ _ : Fin n, ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_two, ← sq_abs (v i)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
    _ = _ := by simp

private theorem norm_sub_le_of_squaredEuclideanDistance_le {n : ℕ} {x y q : Rn n}
    (h : squaredEuclideanDistance y q ≤ squaredEuclideanDistance y x) :
    ‖y - q‖ ≤ ((n : ℝ) + 1) * ‖y - x‖ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖y - q‖ ^ 2 ≤ squaredEuclideanDistance y q := norm_sq_le_dotProduct_self _
    _ ≤ squaredEuclideanDistance y x := h
    _ ≤ (n : ℝ) * ‖y - x‖ ^ 2 := dotProduct_self_le_card_mul_sq_norm _
    _ ≤ (((n : ℝ) + 1) * ‖y - x‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

/-- A nonempty closed set admits a global least-squares minimizer at every point. -/
theorem exists_isMinOn_squaredEuclideanDistance_of_isClosed {n : ℕ} {A : Set (Rn n)}
    (hA : IsClosed A) (hNonempty : A.Nonempty) (y : Rn n) :
    ∃ q ∈ A, IsMinOn (squaredEuclideanDistance y) A q := by
  obtain ⟨x, hx⟩ := hNonempty
  let ρ := Real.sqrt (squaredEuclideanDistance y x)
  let K := A ∩ Metric.closedBall y ρ
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρSq : ρ ^ 2 = squaredEuclideanDistance y x :=
    Real.sq_sqrt (dotProduct_self_nonnegative _)
  have hxK : x ∈ K := by
    refine ⟨hx, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hρ, hρSq]
    exact norm_sq_le_dotProduct_self _
  obtain ⟨q, hq, hMin⟩ := ((isCompact_closedBall y ρ).inter_left hA).exists_isMinOn
    ⟨x, hxK⟩ (continuous_squaredEuclideanDistance_right y).continuousOn
  refine ⟨q, hq.1, fun u hu => ?_⟩
  by_cases huBall : u ∈ Metric.closedBall y ρ
  · exact hMin (show u ∈ K from ⟨hu, huBall⟩)
  · have hDist : ρ < ‖y - u‖ := by
      have h := not_le.mp (fun h => huBall (Metric.mem_closedBall.mpr h))
      rwa [dist_comm, dist_eq_norm] at h
    have hSq := (sq_lt_sq₀ hρ (norm_nonneg _)).mpr hDist
    exact (hMin hxK).trans ((hρSq ▸ hSq.le).trans (norm_sq_le_dotProduct_self _))

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- A least-squares minimizer on a differentiable manifold has normal displacement. -/
theorem mem_normalBundle_of_isMinOn_squaredEuclideanDistance
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) {y q : Rn n}
    (hq : q ∈ A) (hMin : IsMinOn (squaredEuclideanDistance y) A q) :
    (q, y - q) ∈ manifoldNormalBundle A := by
  obtain ⟨U, hqU, hU, ⟨T⟩⟩ := hM.local_chart q hq
  have hqAU : q ∈ A ∩ U := ⟨hq, hqU⟩
  have hDomain := T.coord_mapsTo hqAU
  have hRound := T.rightInvOn_coord hqAU
  have hDiff := ((T.contDiffOn_param.contDiffAt (T.isOpen_domain.mem_nhds hDomain)).differentiableAt
    (by exact_mod_cast Nat.ne_zero_of_lt hk)).hasFDerivAt
  have hSub : HasFDerivAt (fun z => y - T.param z) (- fderiv ℝ T.param (T.coord q)) (T.coord q) := by
    simpa only [zero_sub] using (hasFDerivAt_const y (T.coord q)).sub hDiff
  have hF := (hasFDerivAt_dotProduct_self (y - T.param (T.coord q))).comp (T.coord q) hSub
  have hMin' : IsMinOn (squaredEuclideanDistance y ∘ T.param) T.domain (T.coord q) := by
    intro z hz
    change squaredEuclideanDistance y (T.param (T.coord q)) ≤ squaredEuclideanDistance y (T.param z)
    rw [hRound]
    exact hMin (T.bijOn_param.mapsTo hz).1
  have hZero := (hMin'.isLocalMin (T.isOpen_domain.mem_nhds hDomain)).hasFDerivAt_eq_zero hF
  refine ⟨hq, fun v hv => ?_⟩
  obtain ⟨w, rfl⟩ := (T.mem_manifoldTangentBundle_iff hk hU hqAU).mp hv
  have he := congrArg (fun L : Rn d →L[ℝ] ℝ => L w) hZero
  change ((coordinateLinearMap ((2 : ℝ) • (y - T.param (T.coord q)))).comp
    (- fderiv ℝ T.param (T.coord q))) w = 0 at he
  rw [hRound, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    coordinateLinearMap_eq_dotProduct, smul_dotProduct, dotProduct_neg, smul_eq_mul] at he
  change dotProduct (y - q) (fderiv ℝ T.param (T.coord q) w) = 0
  linarith

private theorem exists_ball_strictNearestLocus (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {W : Set (Rn n × Rn n)} (hW : IsOpen W)
    {g : Rn n → Rn n × Rn n}
    (hInv : LeftInvOn g (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalBundle A ∩ W))
    {x : Rn n} (hx : x ∈ A) (hxW : (x, 0) ∈ W) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ q ∈ closure A, q ≠ (g y).1 →
      squaredEuclideanDistance y (g y).1 < squaredEuclideanDistance y q := by
  have hLocal : ∀ a ∈ A, ∃ U, a ∈ U ∧ IsOpen U ∧ U ∩ closure A ⊆ A :=
    ((isLocallyClosed_tfae A).out 0 3).mp hM.isLocallyClosed
  obtain ⟨U, hxU, hU, hUSub⟩ := hLocal x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW (x, 0) hxW
  let C := (n : ℝ) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min R r / C, div_pos (lt_min hR hr) hC, ?_⟩
  intro y hy q hq hNe
  have hSize : C * dist y x < min R r := by
    simpa only [mul_comm] using (lt_div_iff₀ hC).mp (Metric.mem_ball.mp hy)
  have hAgree (u : Rn n) (hu : u ∈ closure A)
      (hMin : IsMinOn (squaredEuclideanDistance y) (closure A) u) : g y = (u, y - u) := by
    have hNorm := norm_sub_le_of_squaredEuclideanDistance_le (hMin (subset_closure hx))
    have hDist : dist u y ≤ ((n : ℝ) + 1) * dist y x := by
      rw [dist_comm u y, dist_eq_norm, dist_eq_norm]
      exact hNorm
    have hClose : dist u x < min R r := calc
      dist u x ≤ dist u y + dist y x := dist_triangle _ _ _
      _ ≤ ((n : ℝ) + 1) * dist y x + dist y x := add_le_add hDist le_rfl
      _ = C * dist y x := by dsimp [C]; ring
      _ < min R r := hSize
    have huA : u ∈ A := hUSub ⟨hRU (Metric.mem_ball.mpr (hClose.trans_le (min_le_left _ _))), hu⟩
    have hNu := hM.mem_normalBundle_of_isMinOn_squaredEuclideanDistance hk huA
      (fun z hz => hMin (subset_closure hz))
    have hDisp : ‖y - u‖ < r := calc
      ‖y - u‖ ≤ ((n : ℝ) + 1) * ‖y - x‖ := hNorm
      _ ≤ C * dist y x := by
        rw [dist_eq_norm]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [C]
        linarith
      _ < r := hSize.trans_le (min_le_right _ _)
    have hWu : (u, y - u) ∈ W := hrW (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_zero_right, max_lt_iff]
      exact ⟨hClose.trans_le (min_le_right _ _), hDisp⟩))
    have hEq := hInv (show (u, y - u) ∈ manifoldNormalBundle A ∩ W from ⟨hNu, hWu⟩)
    change g (u + (y - u)) = (u, y - u) at hEq
    simpa only [add_sub_cancel] using hEq
  obtain ⟨u, hu, hMin⟩ :=
    exists_isMinOn_squaredEuclideanDistance_of_isClosed isClosed_closure ⟨x, subset_closure hx⟩ y
  have hGu := congrArg Prod.fst (hAgree u hu hMin)
  change (g y).1 = u at hGu
  have hLe := hMin hq
  change squaredEuclideanDistance y u ≤ squaredEuclideanDistance y q at hLe
  rw [hGu]
  apply hLe.lt_of_ne
  intro hEq
  have hMinQ : IsMinOn (squaredEuclideanDistance y) (closure A) q := by
    intro z hz
    simpa only [← hEq] using hMin hz
  exact hNe (congrArg Prod.fst (hAgree q hq hMinQ)).symm

/-- Every normal direction of a manifold of order at least two is
realized by a displacement from a nearest point of its closure. -/
theorem exists_isMinOn_along_manifoldNormal
    (hM : IsDefinableSmoothManifold S k d A) (hk : 1 < k) {x v : Rn n}
    (hv : (x, v) ∈ manifoldNormalBundle A) :
    ∃ a : ℝ, 0 < a ∧ IsMinOn (squaredEuclideanDistance (x + a • v)) (closure A) x := by
  obtain ⟨W, _, hW, hZero, _, _, _, _, g, _, _, _, _, hInv⟩ :=
    hM.exists_definable_tubularNeighborhood (r := 1) (by decide) hk
  obtain ⟨δ, hδ, hLocal⟩ :=
    hM.exists_ball_strictNearestLocus (by omega) hW hInv.1 hv.1 (hZero x hv.1).2
  let p (t : ℝ) := (x, t • v)
  let y (t : ℝ) := x + t • v
  have hp : Continuous p := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hy : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have hpZero : p 0 = (x, 0) := by simp [p]
  have hyZero : y 0 = x := by simp [y]
  have hWp : p 0 ∈ W := by rw [hpZero]; exact (hZero x hv.1).2
  have hBy : y 0 ∈ Metric.ball x δ := by rw [hyZero]; exact Metric.mem_ball_self hδ
  have hpNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ W :=
    (hp.continuousAt.tendsto.eventually (hW.mem_nhds hWp)).filter_mono nhdsWithin_le_nhds
  have hyNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ Metric.ball x δ :=
    (hy.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hBy)).filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨a, ha, haW, hay⟩ := (hPos.and (hpNear.and hyNear)).exists
  have hNormal : p a ∈ manifoldNormalBundle A := by
    refine ⟨hv.1, fun w hw => ?_⟩
    change dotProduct (a • v) w = 0
    rw [smul_dotProduct, hv.2 w hw, smul_zero]
  have hgy : g (y a) = p a := hInv.1 ⟨hNormal, haW⟩
  refine ⟨a, ha, fun q hq => ?_⟩
  change squaredEuclideanDistance (y a) x ≤ squaredEuclideanDistance (y a) q
  rcases eq_or_ne q x with rfl | hNe
  · exact le_rfl
  · have hNe' : q ≠ (g (y a)).1 := by rw [hgy]; exact hNe
    have hlt := hLocal (y a) hay q hq hNe'
    rw [hgy] at hlt
    exact hlt.le

/-- On a definable open neighborhood of a manifold of order at least two,
the tubular retraction is the unique Euclidean nearest-point map, even
when distances are minimized over the closure of the manifold. -/
theorem exists_definable_nearestPointProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 1 < k) :
    ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
      ∃ p : Rn n → Rn n, S.DefinableMap Ω p ∧ ContDiffOn ℝ (k - 1 : ℕ) p Ω ∧
        MapsTo p Ω A ∧ EqOn p id A ∧
        ∀ x ∈ Ω, ∀ q ∈ closure A, q ≠ p x →
          squaredEuclideanDistance x (p x) < squaredEuclideanDistance x q := by
  obtain ⟨W, _, hW, hZero, Ω, hΩDef, hΩ, hAΩ, g, hg, hgDiff, hgMap, _, hInv⟩ :=
    hM.exists_definable_tubularNeighborhood (r := k - 1) (by omega) (by omega)
  let p := Prod.fst ∘ g
  have hg₁ : S.DefinableMap (univ : Set (Rn n × Rn n)) Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ
  have hp : S.DefinableMap Ω p := S.definable_comp hg hg₁ (mapsTo_univ _ _)
  let Good := {x ∈ Ω | ∀ q ∈ closure A, q ≠ p x →
    squaredEuclideanDistance x (p x) < squaredEuclideanDistance x q}
  have hGood : S.Definable Good := S.definable_strictNearestLocus
    (S.definableClosure hM.definable_carrier) hΩDef hp
  let V := interior Good
  have hV : S.Definable V := S.definableInterior hGood
  have hVΩ : V ⊆ Ω := interior_subset.trans (fun _ hx => hx.1)
  have hAV : A ⊆ V := by
    intro x hx
    have hxΩ := hAΩ hx
    obtain ⟨δ, hδ, hLocal⟩ := hM.exists_ball_strictNearestLocus (by omega) hW hInv.1 hx (hZero x hx).2
    let O := Metric.ball x δ ∩ Ω
    have hO : IsOpen O := Metric.isOpen_ball.inter hΩ
    have hOG : O ⊆ Good := fun y hy => ⟨hy.2, hLocal y hy.1⟩
    exact interior_maximal hOG hO ⟨Metric.mem_ball_self hδ, hxΩ⟩
  refine ⟨V, hV, isOpen_interior, hAV, p, S.definable_restrict hVΩ hV hp,
    hgDiff.fst.mono hVΩ, fun _ hx => (hgMap (hVΩ hx)).1.1, ?_,
    fun _ hx => (interior_subset hx).2⟩
  intro x hx
  have hG := hInv.1 (hZero x hx)
  change g (x + 0) = (x, 0) at hG
  simpa only [p, comp_apply, add_zero, id_eq] using congrArg Prod.fst hG

/-- At any point admitting a differentiable local selection of nearest
points on the manifold, the gradient of squared distance is twice the
displacement from the nearest point. -/
theorem hasFDerivAt_squaredEuclideanDistance_projection
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    {p : Rn n → Rn n} {P : Rn n →L[ℝ] Rn n} {x : Rn n}
    (hp : HasFDerivAt p P x)
    (hMin : ∀ᶠ y in 𝓝 x, p y ∈ A ∧ IsMinOn (squaredEuclideanDistance y) A (p y)) :
    HasFDerivAt (fun y => squaredEuclideanDistance y (p y))
      (coordinateLinearMap ((2 : ℝ) • (x - p x))) x := by
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart (p x) hMin.self_of_nhds.1
  have hNear := hp.continuousAt.tendsto.eventually (hU.mem_nhds hxU)
  have hNormal : ∀ᶠ y in 𝓝 x, (p y, y - p y) ∈ T.normalBundle := by
    filter_upwards [hNear, hMin] with y hyU hy
    rw [← T.manifoldNormalBundle_inter_eq hk hU]
    exact ⟨hM.mem_normalBundle_of_isMinOn_squaredEuclideanDistance hk hy.1 hy.2, hyU, mem_univ _⟩
  exact T.hasFDerivAt_squaredNormalDisplacement hk hp hNormal

/-- The squared Euclidean distance has one more derivative than a
smooth selection of nearest points on a manifold. -/
theorem contDiffOn_squaredEuclideanDistance_projection
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) {r : ℕ} (hr : 0 < r)
    {Ω : Set (Rn n)} (hΩ : IsOpen Ω) {p : Rn n → Rn n} (hp : ContDiffOn ℝ r p Ω)
    (hMap : MapsTo p Ω A) (hMin : ∀ y ∈ Ω, IsMinOn (squaredEuclideanDistance y) A (p y)) :
    ContDiffOn ℝ (r + 1 : ℕ) (fun y => squaredEuclideanDistance y (p y)) Ω := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart (p x) (hMap hx)
  let V := Ω ∩ p ⁻¹' U
  have hV : IsOpen V := hp.continuousOn.isOpen_inter_preimage hΩ hU
  have hSub : V ⊆ Ω := inter_subset_left
  refine ⟨V, hV, ⟨hx, hxU⟩, ?_⟩
  rw [inter_eq_right.mpr hSub]
  apply T.contDiffOn_squaredNormalDisplacement hk hr hV (hp.mono hSub)
  intro y hy
  rw [← T.manifoldNormalBundle_inter_eq hk hU]
  exact ⟨hM.mem_normalBundle_of_isMinOn_squaredEuclideanDistance hk (hMap hy.1) (hMin y hy.1),
    hy.2, mem_univ _⟩

end IsDefinableSmoothManifold

end LeanOMIN
