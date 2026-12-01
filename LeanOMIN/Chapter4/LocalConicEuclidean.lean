import LeanOMIN.Chapter4.LocalConicStructure
import LeanOMIN.Chapter5.DefinableHomeomorph
import LeanOMIN.Chapter6.DefinableSquareRoot
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Function

namespace LeanOMIN

/-- The Euclidean distance to `a` in the standard real coordinates. -/
noncomputable def euclideanRadius {n : ℕ} (a x : Rn n) : ℝ :=
  dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 a)

theorem continuous_euclideanRadius {n : ℕ} (a : Rn n) : Continuous (euclideanRadius a) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).dist continuous_const

theorem euclideanRadius_nonneg {n : ℕ} (a x : Rn n) : 0 ≤ euclideanRadius a x := dist_nonneg

@[simp] theorem euclideanRadius_self {n : ℕ} (a : Rn n) : euclideanRadius a a = 0 := dist_self _

@[simp] theorem euclideanRadius_eq_zero_iff {n : ℕ} {a x : Rn n} : euclideanRadius a x = 0 ↔ x = a := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  change dist (e x) (e a) = 0 ↔ x = a
  exact dist_eq_zero.trans e.injective.eq_iff

theorem euclideanRadius_conePoint {n : ℕ} (a x : Rn n) {t : ℝ} (ht : 0 ≤ t) :
    euclideanRadius a (conePoint a t x) = t * euclideanRadius a x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  change dist (e (conePoint a t x)) (e a) = t * dist (e x) (e a)
  simp [conePoint, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem euclideanRadius_eq_sqrt_dotProduct {n : ℕ} (a x : Rn n) :
    euclideanRadius a x = Real.sqrt (dotProduct (x - a) (x - a)) := by
  have hSq : euclideanRadius a x ^ 2 = dotProduct (x - a) (x - a) := by
    rw [euclideanRadius, EuclideanSpace.dist_sq_eq]
    simp [dotProduct, Real.dist_eq, pow_two]
  rw [← hSq, Real.sqrt_sq (show 0 ≤ euclideanRadius a x from dist_nonneg)]

theorem OMinStructure.definable_euclideanRadius (S : OMinStructure) {n : ℕ} (a : Rn n) :
    S.DefinableMap (univ : Set (Rn n)) (euclideanRadius a) := by
  let D := (univ : Set (Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hV : S.DefinableMap D (fun x => x - a) := by
    apply S.definableMap_of_coordinateRn hD
    intro i
    exact OMinStructure.definableMap_sub (S.definableCoordinateEval i) (S.definable_const D (a i) hD)
  have hQ := S.definableMap_dotProduct hD hV hV
  have hPos (x : Rn n) : 0 ≤ dotProduct (x - a) (x - a) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h := S.definable_comp hQ S.definableMap_sqrtOn_nonnegative (fun x _ => hPos x)
  rw [show euclideanRadius a = (fun x => Real.sqrt (dotProduct (x - a) (x - a))) from
    funext (euclideanRadius_eq_sqrt_dotProduct a)]
  exact h

/-- Coste, Theorem 4.10, using the Euclidean metric on the coordinates.
The cone homeomorphism fixes the sphere and preserves Euclidean radius. -/
theorem OMinStructure.exists_definable_localCone_euclidean (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hClosed : IsClosed A) {a : Rn n} (ha : a ∈ A) :
    ∃ r > 0, let B := {x ∈ A | euclideanRadius a x = r}
      let C := insert a (coneOver a B)
      ∃ e : DefinableHomeomorph S C {x ∈ A | euclideanRadius a x ≤ r},
        EqOn e.forward id B ∧ ∀ x ∈ C, euclideanRadius a (e.forward x) = euclideanRadius a x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let f := euclideanRadius a
  have hcf : Continuous f := continuous_euclideanRadius a
  have hf := S.definable_euclideanRadius a
  have ha0 : f a = 0 := dist_self _
  have hNonneg (x : Rn n) : 0 ≤ f x := dist_nonneg
  have hUnique (x : Rn n) (hx : f x = 0) : x = a := e.injective (dist_eq_zero.mp hx)
  let U := {x : Rn n | f x ≤ 1}
  have hU : S.Definable U := by
    have h := S.definable_preimageOn hf (S.definableIcc 0 1)
    convert h using 1
    ext x
    change f x ≤ 1 ↔ x ∈ univ ∧ f x ∈ Icc 0 1
    exact ⟨fun hx => ⟨mem_univ _, hNonneg x, hx⟩, fun hx => hx.2.2⟩
  have hUCompact : IsCompact U := by
    have he : U = e.symm '' Metric.closedBall (e a) 1 := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change dist (e (e.symm y)) (e a) ≤ 1
        rwa [e.apply_symm_apply]
    rw [he]
    exact (isCompact_closedBall _ _).image e.symm.continuous
  let X := A ∩ U
  have hX : S.Definable X := S.definable_inter hA hU
  have hXCompact : IsCompact X := hUCompact.of_isClosed_subset (hClosed.inter hUCompact.isClosed) inter_subset_right
  have hScale (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Rn n) (_ : x ∈ X) :
      f (conePoint a t x) = t * f x := euclideanRadius_conePoint a x ht.1
  have haX : a ∈ X := ⟨ha, show f a ≤ 1 from ha0.trans_le zero_le_one⟩
  obtain ⟨r, hr, hr1, g, hg, hgc, hBij, hAgree, hPreserve⟩ :=
    S.exists_definable_conicalSublevel hX hXCompact (S.definable_restrict (subset_univ X) hX hf)
      hcf.continuousOn haX ha0 (fun x _ => hNonneg x) (fun x _ => hUnique x) hScale
  let B := {x ∈ A | f x = r}
  let C := insert a (coneOver a B)
  have hB : {x ∈ X | f x = r} = B := by
    ext x
    change ((x ∈ A ∧ f x ≤ 1) ∧ f x = r) ↔ x ∈ A ∧ f x = r
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hr1.le⟩, h.2⟩⟩
  have hQ : {x ∈ X | f x ≤ r} = {x ∈ A | f x ≤ r} := by
    ext x
    change ((x ∈ A ∧ f x ≤ 1) ∧ f x ≤ r) ↔ x ∈ A ∧ f x ≤ r
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hr1.le⟩, h.2⟩⟩
  have hBCompact : IsCompact B := hB ▸ hXCompact.of_isClosed_subset
    (hXCompact.isClosed.inter (isClosed_eq hcf continuous_const)) inter_subset_left
  have hCCompact : IsCompact C := ((isCompact_Icc.prod hBCompact).image (continuous_conePoint a)).insert a
  rw [hB] at hg hgc hBij hAgree hPreserve
  rw [hQ] at hBij
  let E := DefinableHomeomorph.of_invFunOn hBij hg (S.definableMap_invFunOn hg hBij) hgc
    (continuousOn_invFunOn_of_compact_bijOn hCCompact hgc hBij)
  exact ⟨r, hr, E, hAgree, fun _ hx => hPreserve hx⟩

end LeanOMIN
