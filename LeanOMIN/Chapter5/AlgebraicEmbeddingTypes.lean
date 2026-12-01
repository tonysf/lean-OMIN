import LeanOMIN.Chapter5.BoundedDegreePolynomialFamily
import LeanOMIN.Chapter5.HardtFiberTypes

open Set

namespace LeanOMIN

/-- A finite collection of subsets represents the ambient definable
homeomorphism types of the simultaneous zero sets of degree-bounded equations. -/
def HasFiniteAlgebraicEmbeddingTypes (S : OMinStructure) (n d : ℕ) : Prop :=
  ∃ Q : Set (Set (Rn n)), Q.Finite ∧
    ∀ ps : List (MvPolynomial (Fin n) ℝ), (∀ P ∈ ps, P.totalDegree ≤ d) →
      ∃ V ∈ Q, ∃ e : DefinableHomeomorph S (univ : Set (Rn n)) univ,
        e.forward '' V = polynomialSystemZeroSet ps

/-- Coste, Theorem 5.26, from compatible fiber types of the degree-bounded
coefficient family inside the entire ambient space. -/
theorem hasFiniteAlgebraicEmbeddingTypes_of_coefficientFiberTypes {S : OMinStructure}
    {n d : ℕ} (h : HasFiniteCompatibleFiberTypes S
      (univ : Set (Rn (polynomialCoefficientDimension n (2 * d))))
      (univ : Set (Rn (polynomialCoefficientDimension n (2 * d)) × Rn n))
      (fun _ : Unit => boundedPolynomialZeroFamily n (2 * d))) :
    HasFiniteAlgebraicEmbeddingTypes S n d := by
  obtain ⟨R, hR, _, hRep⟩ := h
  let Z := boundedPolynomialZeroFamily n (2 * d)
  refine ⟨(familyFiber Z) '' R, hR.image _, fun ps hps => ?_⟩
  obtain ⟨t, ht⟩ := exists_boundedPolynomialZeroFamily_fiber ps hps
  obtain ⟨r, hr, e, he⟩ := hRep t (mem_univ t)
  have hCompat (x : Rn n) : e.forward x ∈ familyFiber Z t ↔ x ∈ familyFiber Z r :=
    he () x (mem_univ (r, x))
  refine ⟨familyFiber Z r, mem_image_of_mem _ hr, e, ?_⟩
  rw [← ht]
  ext x
  change x ∈ e.forward '' familyFiber Z r ↔ x ∈ familyFiber Z t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hCompat y).mpr hy
  · intro hx
    obtain ⟨y, _, hEq⟩ := e.bijOn.surjOn (mem_univ (t, x))
    exact ⟨y, (hCompat y).mp (hEq.symm ▸ hx), hEq⟩

/-- Coste, Theorem 5.26, assuming compatible triangulation for closed bounded
generic fibers over the coefficient space. -/
theorem OMinStructure.hasFiniteAlgebraicEmbeddingTypes_of_generic_triangulation (S : OMinStructure)
    (n d : ℕ) (hTri : S.HasClosedBoundedGenericTriangulation
      (polynomialCoefficientDimension n (2 * d)) n (Option Unit)) :
    HasFiniteAlgebraicEmbeddingTypes S n d := by
  let m := polynomialCoefficientDimension n (2 * d)
  let Z := boundedPolynomialZeroFamily n (2 * d)
  have hX : DefinableSetOf S.Definable (univ : Set (Rn m × Rn n)) := S.definable_univ
  have hY (_ : Unit) : DefinableSetOf S.Definable Z := S.definable_boundedPolynomialZeroFamily n (2 * d)
  obtain ⟨_, hP, hTriv⟩ := S.exists_hardt_partition_of_generic_triangulation hTri hX hY
    (fun _ => subset_univ Z)
  exact hasFiniteAlgebraicEmbeddingTypes_of_coefficientFiberTypes (hP.hasFiniteCompatibleFiberTypes hTriv)

/-- The one-dimensional algebraic embedding finiteness theorem follows from
unconditional line-fiber Hardt triviality. -/
theorem OMinStructure.hasFiniteAlgebraicEmbeddingTypes_line (S : OMinStructure) (d : ℕ) :
    HasFiniteAlgebraicEmbeddingTypes S 1 d := by
  let m := polynomialCoefficientDimension 1 (2 * d)
  let Z := boundedPolynomialZeroFamily 1 (2 * d)
  have hX : DefinableSetOf S.Definable (univ : Set (Rn m × Rn 1)) := S.definable_univ
  have hY (_ : Unit) : DefinableSetOf S.Definable Z := S.definable_boundedPolynomialZeroFamily 1 (2 * d)
  exact hasFiniteAlgebraicEmbeddingTypes_of_coefficientFiberTypes (S.hasFiniteCompatibleLineFiberTypes hX hY)

/-- Coste, Theorem 5.26. At fixed ambient dimension and degree bound there
are finitely many topological types of algebraic set embeddings. -/
theorem OMinStructure.hasFiniteAlgebraicEmbeddingTypes (S : OMinStructure) (n d : ℕ) :
    HasFiniteAlgebraicEmbeddingTypes S n d :=
  S.hasFiniteAlgebraicEmbeddingTypes_of_generic_triangulation n d
    (S.hasClosedBoundedGenericTriangulation _ _ _)

end LeanOMIN
