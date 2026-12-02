import LeanOMIN.Chapter1.OrderedFieldPolynomialSampling
import LeanOMIN.Chapter1.SemialgebraicPolynomialSpecialization

/-!
# Sign realization on roots of polynomial families

For each parameter, the sampling polynomial is formed from the product of
the nonzero specialized polynomials. Semialgebraic strata record which
factors vanish identically and the degree of the product. On each stratum
the cleared sampling polynomial is
the specialization of a fixed polynomial with polynomial coefficients.
-/

open Set Polynomial
open scoped BigOperators

namespace LeanOMIN.IsSemialgebraic

section Sampling

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m k : ℕ} (ps : Fin k → Polynomial (MvPolynomial (Fin m) K))

private noncomputable def samplingProduct (I : Finset (Fin k)) :
    Polynomial (MvPolynomial (Fin m) K) :=
  ∏ i ∈ I, ps i

private def samplingStratum (I : Finset (Fin k)) (d : ℕ) : Set (Fin m → K) :=
  {x | (∀ i, i ∈ I ↔ (ps i).map (MvPolynomial.eval x) ≠ 0) ∧
    ((samplingProduct ps I).map (MvPolynomial.eval x)).natDegree = d}

omit [IsStrictOrderedRing K] in
private theorem semialgebraic_samplingStratum (I : Finset (Fin k)) (d : ℕ) :
    IsSemialgebraic (samplingStratum ps I d) := by
  let q := samplingProduct ps I
  let S (i : Fin k) := if i ∈ I then {x | (ps i).map (MvPolynomial.eval x) ≠ 0}
    else {x | (ps i).map (MvPolynomial.eval x) = 0}
  have hS (i : Fin k) : IsSemialgebraic (S i) := by
    by_cases hi : i ∈ I
    · simpa only [S, if_pos hi] using (specialization_eq_zero (ps i)).compl
    · simpa only [S, if_neg hi] using specialization_eq_zero (ps i)
  have he : {x | ∀ i, i ∈ I ↔ (ps i).map (MvPolynomial.eval x) ≠ 0} = ⋂ i, S i := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    apply forall_congr' fun i => ?_
    by_cases hi : i ∈ I <;> simp [S, hi]
  unfold samplingStratum
  exact ((he.symm ▸ iInter_finite hS) : IsSemialgebraic {x | ∀ i, i ∈ I ↔
    (ps i).map (MvPolynomial.eval x) ≠ 0}).inter (specialization_natDegree_eq q d)

private noncomputable def stratumSamplingPolynomial
    (q : Polynomial (MvPolynomial (Fin m) K)) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) K) :=
  let a := q.coeff d ^ 2
  let b := signSampleRadiusNumerator q d
  (C a * X + C b) * (C a * X - C b) * q * (if d = 0 then 1 else q.derivative)

omit [IsStrictOrderedRing K] in
private theorem map_samplingProduct {I : Finset (Fin k)} {x : Fin m → K}
    (hI : ∀ i, i ∈ I ↔ (ps i).map (MvPolynomial.eval x) ≠ 0) :
    (samplingProduct ps I).map (MvPolynomial.eval x) =
      signProduct Finset.univ (fun i => (ps i).map (MvPolynomial.eval x)) := by
  classical
  rw [signProduct_eq_prod_filter]
  calc
    _ = ∏ i ∈ I, (ps i).map (MvPolynomial.eval x) :=
      map_prod (Polynomial.mapRingHom (MvPolynomial.eval x)) ps I
    _ = _ := by
      apply Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hI i

private theorem map_stratumSamplingPolynomial
    (q : Polynomial (MvPolynomial (Fin m) K)) (d : ℕ) (x : Fin m → K)
    (hd : (q.map (MvPolynomial.eval x)).natDegree = d) :
    (stratumSamplingPolynomial q d).map (MvPolynomial.eval x) =
      signSamplePolynomialScaled (q.map (MvPolynomial.eval x)) ((q.map (MvPolynomial.eval x)).coeff d ^ 2)
        (signSampleRadiusNumerator (q.map (MvPolynomial.eval x)) d) := by
  classical
  have hzero : q.derivative.map (MvPolynomial.eval x) = 0 ↔ d = 0 := by
    rw [← Polynomial.derivative_map, ← hd]
    exact ⟨Polynomial.natDegree_eq_zero_of_derivative_eq_zero, Polynomial.derivative_of_natDegree_zero⟩
  by_cases h : d = 0 <;>
    simp [stratumSamplingPolynomial, signSamplePolynomialScaled, signSampleRadiusNumerator,
      Polynomial.coeff_map, Polynomial.map_sum, map_sum, hzero, h]

private theorem map_stratumSamplingPolynomial_ne_zero {I : Finset (Fin k)} {d : ℕ}
    {x : Fin m → K} (hx : x ∈ samplingStratum ps I d) :
    (stratumSamplingPolynomial (samplingProduct ps I) d).map (MvPolynomial.eval x) ≠ 0 := by
  rcases hx with ⟨hI, hd⟩
  let q := (samplingProduct ps I).map (MvPolynomial.eval x)
  have hq : q ≠ 0 := by
    change (samplingProduct ps I).map (MvPolynomial.eval x) ≠ 0
    rw [map_samplingProduct ps hI]
    exact signProduct_ne_zero Finset.univ _
  have ha : q.coeff d ≠ 0 := by
    change q.natDegree = d at hd
    rw [← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  rw [map_stratumSamplingPolynomial _ _ _ hd]
  exact signSamplePolynomialScaled_ne_zero hq (pow_ne_zero 2 ha) _

/-- On each stratum, a polynomial sign vector is realizable precisely
when it is realized at a root of the corresponding sampling polynomial. -/
private theorem mem_signRealizability_iff_sample (hIVT : HasOrderedIntermediateValue K) {I : Finset (Fin k)} {d : ℕ}
    {x : Fin m → K} (hx : x ∈ samplingStratum ps I d) (s : Fin k → SignType) :
    x ∈ signRealizability ps s ↔
      ∃ y : K, ((stratumSamplingPolynomial (samplingProduct ps I) d).map (MvPolynomial.eval x)).IsRoot y ∧
        ∀ i, SignType.sign (((ps i).map (MvPolynomial.eval x)).eval y) = s i := by
  rcases hx with ⟨hI, hd⟩
  constructor
  · rintro ⟨z, hsign⟩
    have he := map_samplingProduct ps hI
    have hd' := hd
    rw [he] at hd'
    obtain ⟨y, hy, hmatch⟩ := exists_isRoot_matching_sign_sample_coefficients_of_orderedIntermediateValue
      hIVT Finset.univ (fun i => (ps i).map (MvPolynomial.eval x)) d hd' z
    refine ⟨y, ?_, fun i => (hmatch i (Finset.mem_univ i)).symm.trans (hsign i)⟩
    rw [map_stratumSamplingPolynomial _ _ _ hd, he]
    exact hy
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

/-- Semialgebraicity of simultaneous sign conditions on the roots of
nonzero specialized polynomials suffices for general sign realizability. -/
theorem signRealizability_of_rootSignRealizability_of_orderedIntermediateValue
    (hIVT : HasOrderedIntermediateValue K) (s : Fin k → SignType)
    (h : ∀ (B : Set (Fin m → K)), IsSemialgebraic B →
      ∀ (q : Polynomial (MvPolynomial (Fin m) K)), (∀ x ∈ B, q.map (MvPolynomial.eval x) ≠ 0) →
      IsSemialgebraic {x | x ∈ B ∧ ∃ y : K, (q.map (MvPolynomial.eval x)).IsRoot y ∧
        ∀ i, SignType.sign (((ps i).map (MvPolynomial.eval x)).eval y) = s i}) :
    IsSemialgebraic (signRealizability ps s) := by
  classical
  let T (I : Finset (Fin k)) (d : Fin ((samplingProduct ps I).natDegree + 1)) :=
    {x | x ∈ samplingStratum ps I d ∧
      ∃ y : K, ((stratumSamplingPolynomial (samplingProduct ps I) d).map (MvPolynomial.eval x)).IsRoot y ∧
        ∀ i, SignType.sign (((ps i).map (MvPolynomial.eval x)).eval y) = s i}
  have he : signRealizability ps s = ⋃ I, ⋃ d, T I d := by
    ext x
    simp only [mem_iUnion, T, mem_setOf_eq]
    constructor
    · intro hx
      let I := Finset.univ.filter (fun i => (ps i).map (MvPolynomial.eval x) ≠ 0)
      let q := samplingProduct ps I
      let d : Fin (q.natDegree + 1) :=
        ⟨(q.map (MvPolynomial.eval x)).natDegree, Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩
      have hB : x ∈ samplingStratum ps I d := by
        exact ⟨fun i => by simp [I], rfl⟩
      exact ⟨I, d, hB, (mem_signRealizability_iff_sample ps hIVT hB s).mp hx⟩
    · rintro ⟨I, d, hB, hy⟩
      exact (mem_signRealizability_iff_sample ps hIVT hB s).mpr hy
  rw [he]
  refine iUnion_finite fun I => iUnion_finite fun d => ?_
  exact h (samplingStratum ps I d) (semialgebraic_samplingStratum ps I d)
    (stratumSamplingPolynomial (samplingProduct ps I) d) (fun _ hx => map_stratumSamplingPolynomial_ne_zero ps hx)

end Sampling

/-- Over the reals, the intermediate value property is automatic. -/
theorem signRealizability_of_rootSignRealizability {m k : ℕ}
    (ps : Fin k → Polynomial (MvPolynomial (Fin m) ℝ)) (s : Fin k → SignType)
    (h : ∀ (B : Set (Rn m)), IsSemialgebraic B →
      ∀ (q : Polynomial (MvPolynomial (Fin m) ℝ)), (∀ x ∈ B, q.map (MvPolynomial.eval x) ≠ 0) →
      IsSemialgebraic {x | x ∈ B ∧ ∃ y : ℝ, (q.map (MvPolynomial.eval x)).IsRoot y ∧
        ∀ i, SignType.sign (((ps i).map (MvPolynomial.eval x)).eval y) = s i}) :
    IsSemialgebraic (signRealizability ps s) :=
  signRealizability_of_rootSignRealizability_of_orderedIntermediateValue ps
    hasOrderedIntermediateValue_real s h

end LeanOMIN.IsSemialgebraic
