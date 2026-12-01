import LeanOMIN.Chapter5.SparsePolynomialFamily
import LeanOMIN.Chapter5.FiniteFunctionTypes

open Set Function

namespace LeanOMIN

/-- The sparse real polynomial family as a scalar-valued definable family map. -/
noncomputable def OMinStructure.sparsePolynomialFamilyMap (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ) :
    DefinableFamilyMap S (univ : Set (Rn (sparsePolynomialParameterDimension n k) × Rn n))
      (FullLineFamily (sparsePolynomialParameterDimension n k)) where
  toFun p := scalarToRn1 (sparsePolynomialEval n k p.1 p.2)
  definable_domain := S.definable_univ
  definable_toFun := OMinStructure.definableMap_scalarToRn1_iff.mpr (S.definable_sparsePolynomialEval hExp n k)
  mapsInto := fun _ _ => mem_univ _

theorem continuous_sparsePolynomialFamilyMap (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ) :
    Continuous (S.sparsePolynomialFamilyMap hExp n k).toFun :=
  continuous_pi fun _ => continuous_sparsePolynomialEval n k

/-- Finitely many topological function types are realized by the polynomials
with at most `k` nonzero terms. -/
def HasFiniteSparsePolynomialTypes (S : OMinStructure) (n k : ℕ) : Prop :=
  ∃ G : Set (Rn n → ℝ), G.Finite ∧
    ∀ P : MvPolynomial (Fin n) ℝ, P.support.card ≤ k →
      ∃ g ∈ G, ∃ (e : DefinableHomeomorph S (univ : Set (Rn n)) univ)
        (L : DefinableHomeomorph S (univ : Set ℝ) univ),
        ∀ x, MvPolynomial.eval (e.forward x) P = L.forward (g x)

/-- Coste, Theorem 5.28, from finite topological function types of the
definable sparse polynomial family. -/
theorem OMinStructure.hasFiniteSparsePolynomialTypes_of_functionTypes (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ)
    (hTypes : HasFiniteFunctionTypes (S.sparsePolynomialFamilyMap hExp n k)) :
    HasFiniteSparsePolynomialTypes S n k := by
  obtain ⟨R, hR, hRep⟩ := hTypes
  refine ⟨(sparsePolynomialEval n k) '' R, hR.image _, fun P hP => ?_⟩
  obtain ⟨t, ht⟩ := exists_sparsePolynomialCoefficients P hP
  obtain ⟨r, hr, e, L, hConj⟩ := hRep t
  let c := DefinableHomeomorph.ofEncoding S ℝ
    (continuous_pi fun _ => continuous_id) (continuous_apply 0)
  refine ⟨sparsePolynomialEval n k r, mem_image_of_mem _ hr, e, (c.trans L).trans c.symm, fun x => ?_⟩
  have h := congrArg rn1ToScalar (hConj x (mem_univ x))
  change rn1ToScalar (scalarToRn1 (sparsePolynomialEval n k t (e.forward x))) =
    rn1ToScalar (L.forward (scalarToRn1 (sparsePolynomialEval n k r x))) at h
  rw [rn1ToScalar_scalarToRn1, ht] at h
  exact h

/-- A finite Hardt partition for the sparse family yields the theorem on
the topological types of sparse polynomials. -/
theorem IsDefinablePartition.hasFiniteSparsePolynomialTypes {S : OMinStructure}
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) {n k : ℕ} {ι : Type*}
    {Y : ι → Set (Rn (sparsePolynomialParameterDimension n k) × Rn n)}
    {P : Set (Set (Rn (sparsePolynomialParameterDimension n k)))} (hP : IsDefinablePartition S univ P)
    (hTriv : ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S (S.sparsePolynomialFamilyMap hExp n k) Y C)) :
    HasFiniteSparsePolynomialTypes S n k :=
  S.hasFiniteSparsePolynomialTypes_of_functionTypes hExp n k (hP.hasFiniteFunctionTypes hTriv)

/-- Coste, Theorem 5.28, assuming generic function models for the sparse
family in an o-minimal expansion defining the exponential. -/
theorem OMinStructure.hasFiniteSparsePolynomialTypes_of_generic_models (S : OMinStructure)
    (hExp : S.DefinableMap (univ : Set ℝ) Real.exp) (n k : ℕ)
    (hModels : ∀ p : DefinableType S (sparsePolynomialParameterDimension n k),
      p.HasGenericFunctionModel (S.sparsePolynomialFamilyMap hExp n k)
        (fun _ : Empty => (∅ : Set (Rn (sparsePolynomialParameterDimension n k) × Rn n)))) :
    HasFiniteSparsePolynomialTypes S n k :=
  S.hasFiniteSparsePolynomialTypes_of_functionTypes hExp n k
    (S.hasFiniteFunctionTypes_of_generic_models (fun i : Empty => i.elim) hModels)

end LeanOMIN
