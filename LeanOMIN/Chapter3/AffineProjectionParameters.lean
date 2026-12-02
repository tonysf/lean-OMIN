import LeanOMIN.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Affine subspaces as orthogonal projection fibers

Coste's Exercise 3.13 parametrizes nonempty affine subspaces by a symmetric
idempotent matrix and a vector fixed by that matrix. The matrix projects
onto the orthogonal complement of the direction of the affine subspace.
-/

open Set Matrix
open scoped Matrix

namespace LeanOMIN

/-- Coste's parameter locus for affine subspaces. -/
def affineProjectionParameters (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Rn n) :=
  {p | p.1.IsSymm ∧ p.1 * p.1 = p.1 ∧ p.1 *ᵥ p.2 = p.2}

private theorem toLpLin_isSymmetric_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toLpLin 2 2 M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric ↔
      M.IsSymm := by
  let e := Matrix.toLpLin (m := Fin n) (n := Fin n) (R := ℝ) 2 2
  have hAdj : e Mᵀ = (e M).adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact M.toEuclideanLin_conjTranspose_eq_adjoint
  constructor
  · intro h
    exact e.injective (hAdj.trans h.adjoint_eq)
  · intro h
    rw [h.eq] at hAdj
    exact (LinearMap.eq_adjoint_iff _ _).mp hAdj

/-- Every nonempty affine subspace is the fiber of a symmetric idempotent
matrix at one of its fixed vectors. -/
theorem exists_projection_eq_affineSubspace {n : ℕ} (L : AffineSubspace ℝ (Rn n))
    (hL : (L : Set (Rn n)).Nonempty) :
    ∃ p : affineProjectionParameters n, (L : Set (Rn n)) = {x | p.val.1 *ᵥ x = p.val.2} := by
  obtain ⟨a, ha⟩ := hL
  let K := L.direction.comap (WithLp.linearEquiv 2 ℝ (Rn n)).toLinearMap
  let e := Matrix.toLpLin (m := Fin n) (n := Fin n) (R := ℝ) 2 2
  let T := Kᗮ.starProjection.toLinearMap
  let M := e.symm T
  have hM : e M = T := e.apply_symm_apply T
  have hMv (x : Rn n) : M *ᵥ x = WithLp.ofLp (T (WithLp.toLp 2 x)) := by
    exact congrArg (fun f => WithLp.ofLp (f (WithLp.toLp 2 x))) hM
  have hS : M.IsSymm := (toLpLin_isSymmetric_iff M).mp (hM.symm ▸ Kᗮ.starProjection_isSymmetric)
  have hI : M * M = M := by
    apply e.injective
    change (Matrix.toLpLin 2 2) (M * M) = e M
    rw [Matrix.toLpLin_mul_same]
    change (e M).comp (e M) = e M
    rw [hM]
    exact congrArg ContinuousLinearMap.toLinearMap (Submodule.isIdempotentElem_starProjection Kᗮ)
  let v := M *ᵥ a
  have hv : M *ᵥ v = v := by
    change M *ᵥ (M *ᵥ a) = M *ᵥ a
    rw [Matrix.mulVec_mulVec, hI]
  refine ⟨⟨(M, v), hS, hI, hv⟩, ?_⟩
  have hzero (x : Rn n) : M *ᵥ x = 0 ↔ x ∈ L.direction := by
    rw [hMv]
    have hker : LinearMap.ker T = K := by
      change Kᗮ.starProjection.ker = K
      rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
    rw [WithLp.ofLp_eq_zero]
    change WithLp.toLp 2 x ∈ LinearMap.ker T ↔ _
    rw [hker]
    rfl
  ext x
  change x ∈ L ↔ M *ᵥ x = M *ᵥ a
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, hzero]
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem ha x).symm

/-- A nonempty affine subspace is the solution set of a square system of linear equations. -/
theorem exists_mulVec_eq_affineSubspace {n : ℕ} (L : AffineSubspace ℝ (Rn n))
    (hL : (L : Set (Rn n)).Nonempty) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (v : Rn n), (L : Set (Rn n)) = {x | M *ᵥ x = v} := by
  obtain ⟨⟨⟨M, v⟩, _⟩, h⟩ := exists_projection_eq_affineSubspace L hL
  exact ⟨M, v, h⟩

/-- The affine subspace encoded by a parameter in Coste's locus. -/
noncomputable def affineProjectionSubspace {n : ℕ} (p : affineProjectionParameters n) :
    AffineSubspace ℝ (Rn n) :=
  AffineSubspace.mk' p.val.2 (LinearMap.ker (Matrix.toLin' p.val.1))

@[simp] theorem mem_affineProjectionSubspace {n : ℕ} (p : affineProjectionParameters n)
    (x : Rn n) : x ∈ affineProjectionSubspace p ↔ p.val.1 *ᵥ x = p.val.2 := by
  change p.val.1 *ᵥ (x - p.val.2) = 0 ↔ _
  rw [Matrix.mulVec_sub, p.property.2.2, sub_eq_zero]

/-- The direction determines the projection matrix, and any point in the
affine subspace determines its offset. -/
theorem affineProjectionSubspace_injective (n : ℕ) :
    Function.Injective (affineProjectionSubspace (n := n)) := by
  intro p q hpq
  let e := Matrix.toLpLin (m := Fin n) (n := Fin n) (R := ℝ) 2 2
  have hproj (r : affineProjectionParameters n) : (e r.val.1).IsSymmetricProjection := by
    refine ⟨?_, (toLpLin_isSymmetric_iff _).mpr r.property.1⟩
    change (e r.val.1).comp (e r.val.1) = e r.val.1
    rw [← Matrix.toLpLin_mul_same, r.property.2.1]
  have hDir := congrArg (fun L : AffineSubspace ℝ (Rn n) => L.direction) hpq
  simp only [affineProjectionSubspace, AffineSubspace.direction_mk'] at hDir
  have hker (M : Matrix (Fin n) (Fin n) ℝ) :
      LinearMap.ker (e M) = (LinearMap.ker (Matrix.toLin' M)).comap
        (WithLp.linearEquiv 2 ℝ (Rn n)).toLinearMap := by
    ext x
    change WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) = 0 ↔ M *ᵥ WithLp.ofLp x = 0
    exact WithLp.toLp_eq_zero 2
  have hkerEq : LinearMap.ker (e p.val.1) = LinearMap.ker (e q.val.1) := by
    rw [hker, hker, hDir]
  have hrange (r : affineProjectionParameters n) :
      LinearMap.range (e r.val.1) = (LinearMap.ker (e r.val.1))ᗮ := by
    simpa only [(hproj r).isSymmetric.adjoint_eq] using (LinearMap.orthogonal_ker (e r.val.1)).symm
  have hMatrix : p.val.1 = q.val.1 := by
    apply e.injective
    apply (hproj p).ext (hproj q)
    rw [hrange, hrange, hkerEq]
  have hp := (mem_affineProjectionSubspace p p.val.2).mpr p.property.2.2
  rw [hpq] at hp
  have hOffset := (mem_affineProjectionSubspace q p.val.2).mp hp
  rw [← hMatrix, p.property.2.2] at hOffset
  exact Subtype.ext (Prod.ext hMatrix hOffset)

/-- Coste, Exercise 3.13(1). The symmetric idempotent and its fixed vector
encode each nonempty affine subspace uniquely. -/
noncomputable def affineProjectionSubspaceEquiv (n : ℕ) :
    affineProjectionParameters n ≃ {L : AffineSubspace ℝ (Rn n) // (L : Set (Rn n)).Nonempty} := by
  let f (p : affineProjectionParameters n) :
      {L : AffineSubspace ℝ (Rn n) // (L : Set (Rn n)).Nonempty} :=
    ⟨affineProjectionSubspace p, ⟨p.val.2, (mem_affineProjectionSubspace p _).mpr p.property.2.2⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    exact affineProjectionSubspace_injective n (congrArg Subtype.val h)
  · intro L
    obtain ⟨p, hp⟩ := exists_projection_eq_affineSubspace L.val L.property
    refine ⟨p, Subtype.ext ?_⟩
    ext x
    change x ∈ affineProjectionSubspace p ↔ x ∈ (L.val : Set (Rn n))
    rw [hp, mem_affineProjectionSubspace]
    rfl

@[simp] theorem mem_affineProjectionSubspaceEquiv {n : ℕ} (p : affineProjectionParameters n)
    (x : Rn n) : x ∈ (affineProjectionSubspaceEquiv n p).val ↔ p.val.1 *ᵥ x = p.val.2 :=
  mem_affineProjectionSubspace p x

end LeanOMIN
