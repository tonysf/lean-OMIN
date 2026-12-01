import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Sign.Defs

/-!
# Real polynomial sign sampling

The roots of a single nonzero polynomial sample all sign vectors of a finite
family of real polynomials. Between consecutive roots of the product of the
nonzero polynomials, Rolle's theorem provides a sample point. Two points
beyond the roots sample the unbounded intervals.
-/

open Set

namespace Polynomial

private theorem eval_sign_eq_on_preconnected (p : ℝ[X]) {s : Set ℝ}
    (hs : IsPreconnected s) (hNoRoot : ∀ z ∈ s, ¬p.IsRoot z) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  let T := (fun z => p.eval z) '' s
  have hT : T.OrdConnected := (hs.image _ p.continuous.continuousOn).ordConnected
  have hZero : (0 : ℝ) ∉ T := by
    rintro ⟨z, hz, hz0⟩
    exact hNoRoot z hz hz0
  have hxT : p.eval x ∈ T := mem_image_of_mem _ hx
  have hyT : p.eval y ∈ T := mem_image_of_mem _ hy
  rcases lt_or_gt_of_ne (show p.eval x ≠ 0 from hNoRoot x hx) with hNeg | hPos
  · have hyNeg : p.eval y < 0 :=
      lt_of_not_ge fun h => hZero (hT.out hxT hyT ⟨hNeg.le, h⟩)
    rw [sign_neg hNeg, sign_neg hyNeg]
  · have hyPos : 0 < p.eval y :=
      lt_of_not_ge fun h => hZero (hT.out hyT hxT ⟨h, hPos.le⟩)
    rw [sign_pos hPos, sign_pos hyPos]

/-- Every sign vector of a finite polynomial family occurs at a root of a
polynomial containing the roots of all nonzero members, at a root of its
nonzero derivative, or at one of two points beyond its roots. -/
theorem exists_matching_sign_sample {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (q : ℝ[X]) (hq : q ≠ 0)
    (hContains : ∀ i ∈ s, p i ≠ 0 → ∀ z, (p i).IsRoot z → q.IsRoot z)
    (B : ℝ) (hBound : ∀ z, q.IsRoot z → |z| < B) (x : ℝ) :
    ∃ y : ℝ,
      (y = -B ∨ y = B ∨ q.IsRoot y ∨ (q.derivative ≠ 0 ∧ q.derivative.IsRoot y)) ∧
        ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  classical
  by_cases hx : q.IsRoot x
  · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), fun _ _ => rfl⟩
  let roots := q.roots.toFinset
  have hMem (z : ℝ) : z ∈ roots ↔ q.IsRoot z := by
    simp only [roots, Multiset.mem_toFinset, mem_roots hq]
  have hSigns {U : Set ℝ} (hU : IsPreconnected U) (hne : ∀ z ∈ U, ¬q.IsRoot z)
      {y : ℝ} (hxU : x ∈ U) (hyU : y ∈ U) (i : ι) (hi : i ∈ s) :
      SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
    by_cases hpi : p i = 0
    · simp [hpi]
    · exact eval_sign_eq_on_preconnected (p i) hU
        (fun z hz hRoot => hne z hz (hContains i hi hpi z hRoot)) hxU hyU
  by_cases hLeft : ∃ z ∈ roots, z < x
  · by_cases hRight : ∃ z ∈ roots, x < z
    · obtain ⟨l, hl, hlx, hmax⟩ := Finset.exists_next_left hLeft
      obtain ⟨r, hr, hxr, hmin⟩ := Finset.exists_next_right hRight
      have hlRoot := (hMem l).mp hl
      have hrRoot := (hMem r).mp hr
      have hd : q.derivative ≠ 0 := by
        intro h0
        have hConst := eq_C_of_derivative_eq_zero h0
        have hc : q.coeff 0 = 0 := calc
          q.coeff 0 = (C (q.coeff 0)).eval l := (eval_C).symm
          _ = q.eval l := congrArg (fun f : ℝ[X] => f.eval l) hConst.symm
          _ = 0 := hlRoot
        exact hq (hConst.trans (by rw [hc, C_0]))
      obtain ⟨y, hy, hyRoot⟩ :=
        exists_deriv_eq_zero (hlx.trans hxr) q.continuous.continuousOn (hlRoot.trans hrRoot.symm)
      have hdRoot : q.derivative.IsRoot y := by
        rwa [IsRoot, ← q.deriv]
      refine ⟨y, Or.inr (Or.inr (Or.inr ⟨hd, hdRoot⟩)), ?_⟩
      refine hSigns isPreconnected_Ioo (fun z hz hRoot => ?_) ⟨hlx, hxr⟩ hy
      rcases lt_trichotomy z x with hlt | rfl | hgt
      · exact hz.1.not_ge (hmax z ((hMem z).mpr hRoot) hlt)
      · exact hx hRoot
      · exact hz.2.not_ge (hmin z ((hMem z).mpr hRoot) hgt)
    · refine ⟨B, Or.inr (Or.inl rfl), ?_⟩
      refine hSigns (U := Ici (min x B)) isPreconnected_Ici (fun z hz hRoot => ?_)
        (mem_Ici.mpr (min_le_left x B)) (mem_Ici.mpr (min_le_right x B))
      rcases le_total x B with h | h
      · have hxz : x ≤ z := by simpa only [mem_Ici, min_eq_left h] using hz
        rcases lt_or_eq_of_le hxz with hlt | rfl
        · exact hRight ⟨z, (hMem z).mpr hRoot, hlt⟩
        · exact hx hRoot
      · have hBz : B ≤ z := by simpa only [mem_Ici, min_eq_right h] using hz
        exact (abs_lt.mp (hBound z hRoot)).2.not_ge hBz
  · refine ⟨-B, Or.inl rfl, ?_⟩
    refine hSigns (U := Iic (max x (-B))) isPreconnected_Iic (fun z hz hRoot => ?_)
      (mem_Iic.mpr (le_max_left x (-B))) (mem_Iic.mpr (le_max_right x (-B)))
    rcases le_total x (-B) with h | h
    · have hzB : z ≤ -B := by simpa only [mem_Iic, max_eq_right h] using hz
      exact (abs_lt.mp (hBound z hRoot)).1.not_ge hzB
    · have hzx : z ≤ x := by simpa only [mem_Iic, max_eq_left h] using hz
      rcases lt_or_eq_of_le hzx with hlt | rfl
      · exact hLeft ⟨z, (hMem z).mpr hRoot, hlt⟩
      · exact hx hRoot

/-- The nonzero factors of the family, multiplied together. -/
noncomputable def signProduct {K : Type*} [CommSemiring K] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) : K[X] := by
  classical
  exact ∏ i ∈ s, if p i = 0 then 1 else p i

theorem signProduct_ne_zero {K : Type*} [CommSemiring K] [IsDomain K] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) : signProduct s p ≠ 0 := by
  classical
  unfold signProduct
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem signProduct_eq_prod_filter {K : Type*} [CommSemiring K] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) :
    signProduct s p = (by classical exact ∏ i ∈ s.filter (fun i => p i ≠ 0), p i) := by
  classical
  rw [signProduct, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : p i = 0 <;> simp [h]

theorem natDegree_signProduct_le {K : Type*} [CommSemiring K] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) : (signProduct s p).natDegree ≤ ∑ i ∈ s, (p i).natDegree := by
  classical
  unfold signProduct
  refine (natDegree_prod_le s _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : p i = 0 <;> simp [h]

theorem isRoot_signProduct {K : Type*} [CommSemiring K] [IsDomain K] {ι : Type*}
    (s : Finset ι) (p : ι → K[X]) {i : ι} (hi : i ∈ s) (hne : p i ≠ 0)
    {z : K} (hz : (p i).IsRoot z) : (signProduct s p).IsRoot z := by
  classical
  unfold signProduct
  exact (isRoot_prod _ _ _).mpr ⟨i, hi, by simpa only [if_neg hne] using hz⟩

/-- The product polynomial, its derivative when nonzero, and the factors
for the two outer sample points. Its roots are sufficient for sign sampling. -/
noncomputable def signSamplePolynomial {K : Type*} [CommRing K] (q : K[X]) (B : K) :
    K[X] := by
  classical
  exact (X + C B) * (X - C B) * q * (if q.derivative = 0 then 1 else q.derivative)

theorem signSamplePolynomial_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {q : K[X]} (hq : q ≠ 0) (B : K) : signSamplePolynomial q B ≠ 0 := by
  classical
  have hLeft : (X + C B : K[X]) ≠ 0 := by
    simpa only [C_neg, sub_neg_eq_add] using (X_sub_C_ne_zero (-B))
  have hDeriv : (if q.derivative = 0 then 1 else q.derivative) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hLeft (X_sub_C_ne_zero B)) hq) hDeriv

theorem natDegree_signSamplePolynomial_le {K : Type*} [CommRing K] [Nontrivial K]
    (q : K[X]) (B : K) : (signSamplePolynomial q B).natDegree ≤ 2 * q.natDegree + 2 := by
  classical
  unfold signSamplePolynomial
  have hDeriv : (if q.derivative = 0 then 1 else q.derivative).natDegree ≤ q.natDegree := by
    split_ifs
    · simp
    · exact (natDegree_derivative_le q).trans (Nat.sub_le _ _)
  have hOuter : ((X + C B) * (X - C B)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by simp)
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add_right hOuter _))
    hDeriv) |>.trans (by omega)

theorem isRoot_signSamplePolynomial {K : Type*} [CommRing K] [IsDomain K]
    {q : K[X]} {B y : K}
    (hy : y = -B ∨ y = B ∨ q.IsRoot y ∨ (q.derivative ≠ 0 ∧ q.derivative.IsRoot y)) :
    (signSamplePolynomial q B).IsRoot y := by
  classical
  simp only [IsRoot, signSamplePolynomial, eval_mul, eval_add, eval_X, eval_C, eval_sub]
  rcases hy with rfl | rfl | hq | ⟨hne, hd⟩
  · rw [neg_add_cancel, zero_mul, zero_mul, zero_mul]
  · rw [sub_self, mul_zero, zero_mul, zero_mul]
  · rw [show q.eval y = 0 from hq, mul_zero, zero_mul]
  · rw [if_neg hne, show q.derivative.eval y = 0 from hd, mul_zero]

/-- A single nonzero polynomial of sample points suffices for every real
sign vector of a finite polynomial family. -/
theorem exists_isRoot_matching_sign_sample {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (B : ℝ) (hBound : ∀ z, (signProduct s p).IsRoot z → |z| < B) (x : ℝ) :
    ∃ y : ℝ, (signSamplePolynomial (signProduct s p) B).IsRoot y ∧
      ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  obtain ⟨y, hy, hsign⟩ :=
    exists_matching_sign_sample s p (signProduct s p) (signProduct_ne_zero s p)
      (fun _ hi hne _ hz => isRoot_signProduct s p hi hne hz) B hBound x
  exact ⟨y, isRoot_signSamplePolynomial hy, hsign⟩

/-- Cauchy's bound gives coefficient-based outer sample points. -/
theorem exists_isRoot_matching_sign_sample_cauchy {ι : Type*} (s : Finset ι)
    (p : ι → ℝ[X]) (x : ℝ) :
    ∃ y : ℝ, (signSamplePolynomial (signProduct s p) (signProduct s p).cauchyBound).IsRoot y ∧
      ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  refine exists_isRoot_matching_sign_sample s p _ (fun z hz => ?_) x
  have h := hz.norm_lt_cauchyBound (signProduct_ne_zero s p)
  simpa only [Real.norm_eq_abs] using (show ‖z‖ < (signProduct s p).cauchyBound from h)

/-- The numerator of a root bound computed from the coefficients. Dividing by
the squared leading coefficient gives a bound for a polynomial of degree `d`. -/
noncomputable def signSampleRadiusNumerator {K : Type*} [CommSemiring K]
    (q : K[X]) (d : ℕ) : K :=
  2 * q.coeff d ^ 2 + ∑ i ∈ Finset.range d, q.coeff i ^ 2

/-- Every real root lies strictly between the two sample endpoints with
radius given by a quotient of polynomials in the coefficients. -/
theorem IsRoot.abs_lt_signSampleRadius {q : ℝ[X]} (hq : q ≠ 0) {d : ℕ}
    (hd : q.natDegree = d) {z : ℝ} (hz : q.IsRoot z) :
    |z| < signSampleRadiusNumerator q d / q.coeff d ^ 2 := by
  subst d
  let a := |q.leadingCoeff|
  let A := ∑ i ∈ Finset.range q.natDegree, q.coeff i ^ 2
  have ha : 0 < a := abs_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let H : NNReal := ⟨(a ^ 2 + A) / a, div_nonneg (add_nonneg (sq_nonneg _) hA) ha.le⟩
  let M : NNReal := (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊)
  have hmax : M ≤ H := by
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff i‖ ≤ (a ^ 2 + A) / a
    rw [Real.norm_eq_abs, le_div_iff₀ ha]
    have hc : q.coeff i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (q.coeff j)) hi
    have hsq := sq_nonneg (|q.coeff i| - a)
    rw [sub_sq, sq_abs] at hsq
    have hm := mul_nonneg (abs_nonneg (q.coeff i)) ha.le
    nlinarith
  have hmaxReal : (M : ℝ) ≤ (a ^ 2 + A) / a := NNReal.coe_le_coe.mpr hmax
  have hCauchy : (q.cauchyBound : ℝ) ≤ (2 * a ^ 2 + A) / a ^ 2 := calc
    _ = (M : ℝ) / a + 1 := by
      simp [cauchyBound, M, a, Real.norm_eq_abs]
    _ ≤ ((a ^ 2 + A) / a) / a + 1 := by
      exact add_le_add (div_le_div_of_nonneg_right hmaxReal ha.le) le_rfl
    _ = _ := by
      field_simp [ha.ne']
      ring
  have hnorm := hz.norm_lt_cauchyBound hq
  have hAbs : |z| < (q.cauchyBound : ℝ) := by
    simpa only [coe_nnnorm, Real.norm_eq_abs] using NNReal.coe_lt_coe.mpr hnorm
  simpa only [a, A, sq_abs, signSampleRadiusNumerator, coeff_natDegree] using hAbs.trans_le hCauchy

/-- Sample polynomial with the endpoint denominators cleared. Its
coefficients require only ring operations and the derivative zero test. -/
noncomputable def signSamplePolynomialScaled {K : Type*} [CommRing K]
    (q : K[X]) (a b : K) : K[X] := by
  classical
  exact (C a * X + C b) * (C a * X - C b) * q * (if q.derivative = 0 then 1 else q.derivative)

theorem signSamplePolynomialScaled_eq {K : Type*} [Field K] (q : K[X]) {a : K}
    (ha : a ≠ 0) (b : K) :
    signSamplePolynomialScaled q a b = C (a ^ 2) * signSamplePolynomial q (b / a) := by
  classical
  have hC : C a * C (b / a) = C b := by
    rw [← C_mul, mul_comm, div_mul_cancel₀ _ ha]
  unfold signSamplePolynomialScaled signSamplePolynomial
  rw [← hC, C_pow]
  ring

theorem signSamplePolynomialScaled_ne_zero {K : Type*} [Field K] {q : K[X]}
    (hq : q ≠ 0) {a : K} (ha : a ≠ 0) (b : K) :
    signSamplePolynomialScaled q a b ≠ 0 := by
  rw [signSamplePolynomialScaled_eq q ha]
  exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ ha)) (signSamplePolynomial_ne_zero hq _)

theorem natDegree_signSamplePolynomialScaled_le {K : Type*} [Field K] (q : K[X]) {a : K}
    (ha : a ≠ 0) (b : K) : (signSamplePolynomialScaled q a b).natDegree ≤ 2 * q.natDegree + 2 := by
  rw [signSamplePolynomialScaled_eq q ha]
  exact natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using
    natDegree_signSamplePolynomial_le q (b / a))

/-- Some root of the polynomial formed using only coefficients and ring
operations matches every given sign vector of the original family. -/
theorem exists_isRoot_matching_sign_sample_coefficients {ι : Type*} (s : Finset ι)
    (p : ι → ℝ[X]) (d : ℕ) (hd : (signProduct s p).natDegree = d) (x : ℝ) :
    ∃ y : ℝ, (signSamplePolynomialScaled (signProduct s p) ((signProduct s p).coeff d ^ 2)
      (signSampleRadiusNumerator (signProduct s p) d)).IsRoot y ∧
      ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  have hq := signProduct_ne_zero s p
  have ha : (signProduct s p).coeff d ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq
  obtain ⟨y, hy, hsign⟩ :=
    exists_isRoot_matching_sign_sample s p _ (fun z hz => hz.abs_lt_signSampleRadius hq hd) x
  refine ⟨y, ?_, hsign⟩
  rw [signSamplePolynomialScaled_eq _ (pow_ne_zero 2 ha), IsRoot, eval_mul]
  exact mul_eq_zero.mpr (Or.inr hy)

end Polynomial
