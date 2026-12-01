import LeanOMIN.Chapter4.RadialBodies
import LeanOMIN.Chapter4.SimplexGeometry

open Set Function

namespace LeanOMIN

/-- A compact convex set is the cone from any intrinsic interior point on its
intrinsic boundary. The nonvertex points have unique radial representations. -/
theorem exists_coneRepresentation_intrinsicFrontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {a : E} (hCompact : IsCompact Q) (hConvex : Convex ℝ Q)
    (ha : a ∈ intrinsicInterior ℝ Q) :
    Q = insert a (coneOver a (Q \ intrinsicInterior ℝ Q)) ∧
      HasUniqueRays a (Q \ intrinsicInterior ℝ Q) := by
  let P := affineSpan ℝ Q
  have haQ := intrinsicInterior_subset ha
  let aP : P := ⟨a, subset_affineSpan ℝ Q haQ⟩
  letI : Nonempty P := ⟨aP⟩
  let e : P ≃ᵃⁱ[ℝ] P.direction := AffineIsometryEquiv.constVSub ℝ aP
  let c : P.direction →ᵃ[ℝ] E := P.subtype.comp e.symm.toAffineEquiv.toAffineMap
  let Q' := c ⁻¹' Q
  have hInterior : intrinsicInterior ℝ Q = c '' interior Q' := by
    rw [intrinsicInterior]
    let U : Set P := (Subtype.val : P → E) ⁻¹' Q
    change Subtype.val '' interior U =
      (fun z => (e.symm.toHomeomorph z).val) '' interior (e.symm.toHomeomorph ⁻¹' U)
    rw [← e.symm.toHomeomorph.preimage_interior,
      ← Set.image_image Subtype.val e.symm.toHomeomorph, e.symm.toHomeomorph.image_preimage]
  obtain ⟨a', ha', hae⟩ := hInterior ▸ ha
  have hLift {x : E} (hx : x ∈ Q) : ∃ x' ∈ Q', c x' = x := by
    let xP : P := ⟨x, subset_affineSpan ℝ Q hx⟩
    have he : c (e xP) = x := congrArg (fun y : P => y.val) (e.symm_apply_apply xP)
    exact ⟨e xP, show c (e xP) ∈ Q from he.symm ▸ hx, he⟩
  have hConvex' : Convex ℝ Q' := hConvex.affine_preimage c
  apply exists_coneRepresentation_of_rayExtension hCompact haQ
  · intro x hx r hr
    rw [conePoint_eq_combo a x r]
    exact hConvex haQ hx.1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  · intro x hx r hr hIn
    obtain ⟨x', hx', hxe⟩ := hLift hx.1
    apply hIn.2
    rw [hInterior, ← hae, ← hxe, ← map_conePoint]
    refine ⟨conePoint a' r x', ?_, rfl⟩
    rw [conePoint_eq_combo]
    exact hConvex'.combo_interior_self_mem_interior ha' hx'
      (sub_pos.mpr hr.2) hr.1.le (sub_add_cancel _ _)
  · intro x hx hxB _
    have hxInt : x ∈ intrinsicInterior ℝ Q := Classical.byContradiction fun h => hxB ⟨hx, h⟩
    obtain ⟨x', hx', hxe⟩ := hInterior ▸ hxInt
    let ray := fun r : ℝ => conePoint a' r x'
    have hCont : Continuous ray :=
      (continuous_conePoint a').comp (continuous_id.prodMk continuous_const)
    let T := ray ⁻¹' interior Q'
    have hOpen : IsOpen T := isOpen_interior.preimage hCont
    have h1 : (1 : ℝ) ∈ T := by simpa only [T, ray, mem_preimage, conePoint_one] using hx'
    obtain ⟨ε, hε, hεBall⟩ := Metric.isOpen_iff.mp hOpen 1 h1
    have hNear : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      linarith
    have hRay := hεBall hNear
    refine ⟨1 + ε / 2, by linarith, ?_⟩
    rw [← hae, ← hxe, ← map_conePoint]
    change ray (1 + ε / 2) ∈ interior Q' at hRay
    exact (interior_subset hRay : ray (1 + ε / 2) ∈ Q')

/-- Radial coordinates from an intrinsic interior point of a closed simplex. -/
theorem exists_coneRepresentation_simplex {n : ℕ} {s : Finset (Rn n)} {a : Rn n}
    (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Rn n)))) :
    let Q := convexHull ℝ (s : Set (Rn n))
    let B := Q \ intrinsicInterior ℝ Q
    Q = insert a (coneOver a B) ∧ HasUniqueRays a B :=
  exists_coneRepresentation_intrinsicFrontier (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ha

end LeanOMIN
