import LeanOMIN.Chapter1.SemialgebraicSignFormulas
import LeanOMIN.Chapter3.AffineProjectionParameters
import LeanOMIN.Chapter3.CellFibers

/-!
# Affine sections of definable sets

Matrix entries and right-hand sides give Euclidean parameters for systems
of linear equations. Their incidence relation is semialgebraic, so the
definable family of sections has a uniform bound on connected components.
-/

open Set
open scoped BigOperators Matrix

namespace LeanOMIN

/-- Matrix encoded in the first block of an affine-section parameter. -/
def affineSectionMatrix {n : ℕ} (a : Rn (n * n + n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => a (Fin.castAdd n (finProdFinEquiv (i, j)))

/-- Right-hand side encoded in the second block of an affine-section parameter. -/
def affineSectionRhs {n : ℕ} (a : Rn (n * n + n)) : Rn n :=
  fun i => a (Fin.natAdd (n * n) i)

/-- Encode a matrix and right-hand side as affine-section parameters. -/
def affineSectionParameter {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Rn n) :
    Rn (n * n + n) :=
  Fin.append (fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) v

@[simp] theorem affineSectionMatrix_parameter {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Rn n) :
    affineSectionMatrix (affineSectionParameter M v) = M := by
  ext i j
  unfold affineSectionMatrix affineSectionParameter
  rw [Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem affineSectionRhs_parameter {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Rn n) :
    affineSectionRhs (affineSectionParameter M v) = v := by
  funext i
  simp [affineSectionRhs, affineSectionParameter]

@[simp] theorem affineSectionParameter_matrix_rhs {n : ℕ} (a : Rn (n * n + n)) :
    affineSectionParameter (affineSectionMatrix a) (affineSectionRhs a) = a := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp only [affineSectionParameter, Fin.append_left, affineSectionMatrix]
    exact congrArg (fun t => a (Fin.castAdd n t)) (finProdFinEquiv.apply_symm_apply k)
  · simp only [affineSectionParameter, Fin.append_right, affineSectionRhs]

/-- The parameter locus of Coste's symmetric idempotent and fixed-vector pairs. -/
def affineProjectionParameterSet (n : ℕ) : Set (Rn (n * n + n)) :=
  (fun a => (affineSectionMatrix a, affineSectionRhs a)) ⁻¹' affineProjectionParameters n

private def affineProjectionParameterSetEquiv (n : ℕ) :
    affineProjectionParameterSet n ≃ affineProjectionParameters n where
  toFun a := ⟨(affineSectionMatrix a.val, affineSectionRhs a.val), a.property⟩
  invFun p := ⟨affineSectionParameter p.val.1 p.val.2, by
    simpa [affineProjectionParameterSet] using p.property⟩
  left_inv a := Subtype.ext (affineSectionParameter_matrix_rhs a.val)
  right_inv p := Subtype.ext (by simp)

/-- Coste, Exercise 3.13(1), in the coordinates of the algebraic parameter locus. -/
noncomputable def affineProjectionSubspaceCoordinatesEquiv (n : ℕ) :
    affineProjectionParameterSet n ≃ {L : AffineSubspace ℝ (Rn n) // (L : Set (Rn n)).Nonempty} :=
  (affineProjectionParameterSetEquiv n).trans (affineProjectionSubspaceEquiv n)

/-- The parameter locus in Exercise 3.13 is the common zero set of finitely
many polynomial equations. -/
theorem exists_affineProjectionParameterEquations (n : ℕ) :
    ∃ P : (Fin n × Fin n ⊕ (Fin n × Fin n ⊕ Fin n)) → MvPolynomial (Fin (n * n + n)) ℝ,
      affineProjectionParameterSet n = ⋂ i, {a | MvPolynomial.eval a (P i) = 0} := by
  let m (i j : Fin n) : MvPolynomial (Fin (n * n + n)) ℝ :=
    MvPolynomial.X (Fin.castAdd n (finProdFinEquiv (i, j)))
  let v (i : Fin n) : MvPolynomial (Fin (n * n + n)) ℝ :=
    MvPolynomial.X (Fin.natAdd (n * n) i)
  let symm (ij : Fin n × Fin n) := m ij.2 ij.1 - m ij.1 ij.2
  let idem (ij : Fin n × Fin n) := (∑ k, m ij.1 k * m k ij.2) - m ij.1 ij.2
  let fix (i : Fin n) := (∑ k, m i k * v k) - v i
  refine ⟨Sum.elim symm (Sum.elim idem fix), ?_⟩
  ext a
  simp only [affineProjectionParameterSet, mem_preimage, affineProjectionParameters, mem_setOf_eq,
    mem_iInter, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Matrix.IsSymm.ext_iff, Matrix.ext_iff, funext_iff,
    Prod.forall, symm, idem, fix, map_sub, map_sum, map_mul, MvPolynomial.eval_X, sub_eq_zero,
    m, v, Matrix.mulVec, dotProduct, affineSectionMatrix, affineSectionRhs]
  rfl

theorem isSemialgebraic_affineProjectionParameterSet (n : ℕ) :
    IsSemialgebraic (affineProjectionParameterSet n) := by
  obtain ⟨P, h⟩ := exists_affineProjectionParameterEquations n
  rw [h]
  exact IsSemialgebraic.iInter_finite fun i => IsSemialgebraic.zero (P i)

/-- The incidence set of all square systems of linear equations. -/
def affineSectionIncidence (n : ℕ) : Set (Rn ((n * n + n) + n)) :=
  {z | let p := splitAtEquiv (n * n + n) n z
       affineSectionMatrix p.1 *ᵥ p.2 = affineSectionRhs p.1}

theorem isSemialgebraic_affineSectionIncidence (n : ℕ) :
    IsSemialgebraic (affineSectionIncidence n) := by
  let m (i j : Fin n) : MvPolynomial (Fin ((n * n + n) + n)) ℝ :=
    MvPolynomial.X (Fin.castAdd n (Fin.castAdd n (finProdFinEquiv (i, j))))
  let v (i : Fin n) : MvPolynomial (Fin ((n * n + n) + n)) ℝ :=
    MvPolynomial.X (Fin.castAdd n (Fin.natAdd (n * n) i))
  let x (i : Fin n) : MvPolynomial (Fin ((n * n + n) + n)) ℝ :=
    MvPolynomial.X (Fin.natAdd (n * n + n) i)
  let eq (i : Fin n) := (∑ j, m i j * x j) - v i
  have h : affineSectionIncidence n = ⋂ i : Fin n, {z | MvPolynomial.eval z (eq i) = 0} := by
    ext z
    obtain ⟨⟨a, y⟩, rfl⟩ := (splitAtEquiv (n * n + n) n).symm.surjective z
    rw [splitAtEquiv_symm_apply]
    simp [affineSectionIncidence, funext_iff, Matrix.mulVec, dotProduct, affineSectionMatrix,
      affineSectionRhs, eq, m, v, x, sub_eq_zero]
  rw [h]
  exact IsSemialgebraic.iInter_finite fun i => IsSemialgebraic.zero (eq i)

/-- The family of intersections with the affine subspaces represented by
Coste's parameter locus. -/
def affineSectionFamily {n : ℕ} (A : Set (Rn n)) : Set (Rn ((n * n + n) + n)) :=
  rawProdSet (n * n + n) n (affineProjectionParameterSet n) A ∩ affineSectionIncidence n

/-- Coste, Exercise 3.13(2). The family of affine sections of a definable
set is definable. -/
theorem OMinStructure.definable_affineSectionFamily (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) : S.Definable (affineSectionFamily A) :=
  S.definable_inter (S.definable_prod ((isSemialgebraic_affineProjectionParameterSet n).definable S) hA)
    ((isSemialgebraic_affineSectionIncidence n).definable S)

@[simp] theorem coordinateFiber_affineSectionFamily {n : ℕ} (A : Set (Rn n))
    (p : affineProjectionParameters n) :
    coordinateFiber (affineSectionParameter p.val.1 p.val.2) (affineSectionFamily A) =
      A ∩ (affineProjectionSubspace p : Set (Rn n)) := by
  have hp := ((affineProjectionParameterSetEquiv n).symm p).property
  change affineSectionParameter p.val.1 p.val.2 ∈ affineProjectionParameterSet n at hp
  ext x
  simp [coordinateFiber, affineSectionFamily, affineSectionIncidence, hp]

/-- Coste, Exercise 3.13(3). A single bound controls the number of connected
components of all affine sections of a definable set. -/
theorem OMinStructure.uniformBound_connectedComponents_affineSections (S : OMinStructure)
    {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    ∃ k : ℕ, ∀ L : AffineSubspace ℝ (Rn n),
      let B := A ∩ (L : Set (Rn n))
      let components := (fun x => connectedComponentIn B x) '' B
      components.Finite ∧ components.ncard ≤ k := by
  obtain ⟨k, hk⟩ := S.uniformBound_connectedComponents (S.definable_affineSectionFamily hA)
  refine ⟨k, fun L => ?_⟩
  by_cases hL : (L : Set (Rn n)).Nonempty
  · obtain ⟨p, hp⟩ := (affineProjectionSubspaceEquiv n).surjective ⟨L, hL⟩
    have he : affineProjectionSubspace p = L := congrArg Subtype.val hp
    simpa [he] using hk (affineSectionParameter p.val.1 p.val.2)
  · simp [Set.not_nonempty_iff_eq_empty.mp hL]

end LeanOMIN
