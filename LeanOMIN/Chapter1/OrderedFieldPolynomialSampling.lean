import LeanOMIN.Chapter1.PolynomialSignSampling
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Polynomial sign sampling over ordered fields

The coefficient-based bound for outer sample points uses a finite geometric
sum. The polynomial intermediate value property then gives constant signs
between roots and supplies derivative roots between consecutive roots.
-/

open Set Filter
open scoped BigOperators Polynomial Topology

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The polynomial coefficient formula for the sample radius bounds every
root in any ordered field. -/
theorem IsRoot.abs_lt_signSampleRadius_of_orderedField {q : K[X]} (hq : q ≠ 0)
    {d : ℕ} (hd : q.natDegree = d) {z : K} (hz : q.IsRoot z) :
    |z| < signSampleRadiusNumerator q d / q.coeff d ^ 2 := by
  subst d
  let a := |q.leadingCoeff|
  let A := ∑ i ∈ Finset.range q.natDegree, q.coeff i ^ 2
  let H := (a ^ 2 + A) / a
  let t := |z|
  have ha : 0 < a := abs_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range q.natDegree) : |q.coeff i| ≤ H := by
    change |q.coeff i| ≤ (a ^ 2 + A) / a
    rw [le_div_iff₀ ha]
    have hc : q.coeff i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (q.coeff j)) hi
    have hsq := sq_nonneg (|q.coeff i| - a)
    rw [sub_sq, sq_abs] at hsq
    have hm := mul_nonneg (abs_nonneg (q.coeff i)) ha.le
    nlinarith
  have hbound : signSampleRadiusNumerator q q.natDegree / q.coeff q.natDegree ^ 2 =
      H / a + 1 := by
    rw [signSampleRadiusNumerator, coeff_natDegree, ← sq_abs q.leadingCoeff]
    change (2 * a ^ 2 + A) / a ^ 2 = (a ^ 2 + A) / a / a + 1
    field_simp [ha.ne']
    ring
  rw [hbound]
  change t < H / a + 1
  by_contra! hle
  have hHT : H ≤ a * (t - 1) := by
    have h := (div_le_iff₀ ha).mp (le_sub_iff_add_le.mpr hle)
    simpa only [mul_comm] using h
  let T := ∑ i ∈ Finset.range q.natDegree, t ^ i
  have ht : 0 ≤ t := abs_nonneg z
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => pow_nonneg ht i
  have hev : q.leadingCoeff * z ^ q.natDegree =
      -(∑ i ∈ Finset.range q.natDegree, q.coeff i * z ^ i) := by
    simpa only [IsRoot.def, eval_eq_sum_range, Finset.range_add_one, Finset.mem_range,
      lt_self_iff_false, not_false_eq_true, Finset.sum_insert, coeff_natDegree,
      add_eq_zero_iff_eq_neg] using hz
  have hAbs : a * t ^ q.natDegree = |∑ i ∈ Finset.range q.natDegree, q.coeff i * z ^ i| := by
    simpa only [a, t, abs_mul, abs_pow, abs_neg] using congrArg abs hev
  have hImpossible : a * t ^ q.natDegree < a * t ^ q.natDegree := calc
    _ = |∑ i ∈ Finset.range q.natDegree, q.coeff i * z ^ i| := hAbs
    _ ≤ ∑ i ∈ Finset.range q.natDegree, |q.coeff i * z ^ i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range q.natDegree, H * t ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hcoeff i hi) (pow_nonneg ht i)
    _ = H * T := (Finset.mul_sum _ _ _).symm
    _ ≤ (a * (t - 1)) * T := mul_le_mul_of_nonneg_right hHT hT
    _ = a * (T * (t - 1)) := by ring
    _ = a * (t ^ q.natDegree - 1) := by
      dsimp only [T]
      rw [geom_sum_mul]
    _ < a * t ^ q.natDegree := mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) ha
  exact (lt_irrefl _) hImpossible

/-- Polynomials that change sign across an interval have a root in its interior. -/
def HasOrderedIntermediateValue (K : Type*) [Field K] [LinearOrder K] : Prop :=
  ∀ (p : K[X]) ⦃a b : K⦄, a < b → p.eval a * p.eval b < 0 → ∃ z ∈ Ioo a b, p.IsRoot z

theorem hasOrderedIntermediateValue_real : HasOrderedIntermediateValue ℝ := by
  intro p a b hab h
  have hZero : (0 : ℝ) ∈ (fun x => p.eval x) '' Icc a b := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨z, hz, he⟩ := hZero
  change p.eval z = 0 at he
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, he⟩
  · intro hn
    rw [hn, he, zero_mul] at h
    exact (lt_irrefl _ h)
  · intro hn
    rw [← hn, he, mul_zero] at h
    exact (lt_irrefl _ h)

/-- The sign of a polynomial is constant on an order-connected set containing none
of its roots, provided the ordered field has the polynomial intermediate value property. -/
theorem eval_sign_eq_on_ordConnected (hIVT : HasOrderedIntermediateValue K)
    (p : K[X]) {s : Set K} (hs : s.OrdConnected) (hNoRoot : ∀ z ∈ s, ¬p.IsRoot z)
    {x y : K} (hx : x ∈ s) (hy : y ∈ s) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  by_contra hsign
  have hx0 : p.eval x ≠ 0 := hNoRoot x hx
  have hy0 : p.eval y ≠ 0 := hNoRoot y hy
  have hm : p.eval x * p.eval y < 0 := by
    rcases lt_or_gt_of_ne hx0 with hxn | hxp <;> rcases lt_or_gt_of_ne hy0 with hyn | hyp
    · exact (hsign ((sign_neg hxn).trans (sign_neg hyn).symm)).elim
    · exact mul_neg_of_neg_of_pos hxn hyp
    · exact mul_neg_of_pos_of_neg hxp hyn
    · exact (hsign ((sign_pos hxp).trans (sign_pos hyp).symm)).elim
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz, hr⟩ := hIVT p hxy hm
    exact hNoRoot z (hs.out hx hy (Ioo_subset_Icc_self hz)) hr
  · exact hsign rfl
  · rw [mul_comm] at hm
    obtain ⟨z, hz, hr⟩ := hIVT p hyx hm
    exact hNoRoot z (hs.out hy hx (Ioo_subset_Icc_self hz)) hr

private theorem eventually_sign_eval_eq_of_ne_zero [TopologicalSpace K] [OrderTopology K]
    (p : K[X]) {x : K} (hx : p.eval x ≠ 0) :
    ∀ᶠ z in 𝓝 x, SignType.sign (p.eval z) = SignType.sign (p.eval x) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · filter_upwards [p.continuous.continuousAt.eventually (Iio_mem_nhds hneg)] with z hz
    exact (sign_neg hz).trans (sign_neg hneg).symm
  · filter_upwards [p.continuous.continuousAt.eventually (Ioi_mem_nhds hpos)] with z hz
    exact (sign_pos hz).trans (sign_pos hpos).symm

private theorem eventually_derivative_sign_at_root [TopologicalSpace K] [OrderTopology K]
    {p : K[X]} (hp : p ≠ 0) {a : K} (ha : p.IsRoot a) :
    ∀ᶠ z in 𝓝 a, SignType.sign (p.derivative.eval z) * SignType.sign (z - a) =
      SignType.sign (p.eval z) := by
  let m := p.rootMultiplicity a
  let n := m - 1
  let q := p /ₘ (X - C a) ^ m
  let u := C ((n : K) + 1) * q + (X - C a) * q.derivative
  have hm : m = n + 1 := by
    have hpos : 0 < m := (rootMultiplicity_pos hp).mpr ha
    dsimp only [n]
    omega
  have hq : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  have hp_eq : p = (X - C a) ^ (n + 1) * q := by
    rw [← hm]
    exact (pow_mul_divByMonic_rootMultiplicity_eq p a).symm
  have hp' : p.derivative = (X - C a) ^ n * u := by
    conv_lhs => rw [hp_eq]
    rw [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    dsimp only [u]
    rw [pow_succ]
    ring
  have hu : u.eval a = ((n : K) + 1) * q.eval a := by
    simp [u]
  have hn : (0 : K) < (n : K) + 1 := by positivity
  have hsign : SignType.sign (u.eval a) = SignType.sign (q.eval a) := by
    rw [hu, sign_mul, sign_pos hn, one_mul]
  filter_upwards [eventually_sign_eval_eq_of_ne_zero q hq,
      eventually_sign_eval_eq_of_ne_zero u (hu.symm ▸ mul_ne_zero hn.ne' hq)] with z hqz huz
  rw [hp', hp_eq]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sign_mul, sign_pow]
  rw [huz, hsign, ← hqz, pow_succ]
  ac_rfl

/-- A polynomial intermediate value theorem suffices for Rolle's theorem
between consecutive roots of a nonzero polynomial. -/
theorem exists_isRoot_derivative_between_consecutive (hIVT : HasOrderedIntermediateValue K)
    {p : K[X]} (hp : p ≠ 0) {a b : K} (hab : a < b) (ha : p.IsRoot a) (hb : p.IsRoot b)
    (hNoRoot : ∀ z ∈ Ioo a b, ¬p.IsRoot z) :
    ∃ z ∈ Ioo a b, p.derivative.IsRoot z := by
  letI : TopologicalSpace K := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  letI : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨m, ham⟩
  letI : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨m, hmb⟩
  have hNearA : ∀ᶠ z in 𝓝[>] a, z ∈ Ioo a m := Ioo_mem_nhdsGT ham
  have hNearB : ∀ᶠ z in 𝓝[<] b, z ∈ Ioo m b := Ioo_mem_nhdsLT hmb
  obtain ⟨x, hx, hxsign⟩ :=
    (hNearA.and (nhdsWithin_le_nhds (eventually_derivative_sign_at_root hp ha))).exists
  obtain ⟨y, hy, hysign⟩ :=
    (hNearB.and (nhdsWithin_le_nhds (eventually_derivative_sign_at_root hp hb))).exists
  have hxAB : x ∈ Ioo a b := ⟨hx.1, hx.2.trans hmb⟩
  have hyAB : y ∈ Ioo a b := ⟨ham.trans hy.1, hy.2⟩
  have heq := eval_sign_eq_on_ordConnected hIVT p ordConnected_Ioo hNoRoot hxAB hyAB
  rw [sign_pos (sub_pos.mpr hx.1), mul_one] at hxsign
  rw [sign_neg (sub_lt_zero.mpr hy.2), ← heq, ← hxsign] at hysign
  have hm : p.derivative.eval x * p.derivative.eval y < 0 := by
    apply sign_eq_neg_one_iff.mp
    have hx0 : SignType.sign (p.derivative.eval x) ≠ 0 := by
      rw [hxsign]
      exact fun he => hNoRoot x hxAB (sign_eq_zero_iff.mp he)
    have hy0 : SignType.sign (p.derivative.eval y) ≠ 0 := by
      intro hyZero
      exact hx0 (hysign.symm.trans (by rw [hyZero, zero_mul]))
    rw [sign_mul, ← hysign]
    cases hs : SignType.sign (p.derivative.eval y) with
    | neg => decide
    | zero => exact (hy0 hs).elim
    | pos => decide
  obtain ⟨z, hz, hroot⟩ := hIVT p.derivative (hx.2.trans hy.1) hm
  exact ⟨z, ⟨hxAB.1.trans hz.1, hz.2.trans hyAB.2⟩, hroot⟩

/-- A root of the product, a derivative root, or an outer point realizes
each sign vector of a finite family. The polynomial intermediate value
property suffices over an ordered field. -/
theorem exists_matching_sign_sample_of_orderedIntermediateValue (hIVT : HasOrderedIntermediateValue K)
    {ι : Type*} (s : Finset ι) (p : ι → K[X]) (q : K[X]) (hq : q ≠ 0)
    (hContains : ∀ i ∈ s, p i ≠ 0 → ∀ z, (p i).IsRoot z → q.IsRoot z)
    (B : K) (hBound : ∀ z, q.IsRoot z → |z| < B) (x : K) :
    ∃ y : K,
      (y = -B ∨ y = B ∨ q.IsRoot y ∨ (q.derivative ≠ 0 ∧ q.derivative.IsRoot y)) ∧
        ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  classical
  by_cases hx : q.IsRoot x
  · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), fun _ _ => rfl⟩
  let roots := q.roots.toFinset
  have hMem (z : K) : z ∈ roots ↔ q.IsRoot z := by
    simp only [roots, Multiset.mem_toFinset, mem_roots hq]
  have hSigns {U : Set K} (hU : U.OrdConnected) (hne : ∀ z ∈ U, ¬q.IsRoot z)
      {y : K} (hxU : x ∈ U) (hyU : y ∈ U) (i : ι) (hi : i ∈ s) :
      SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
    by_cases hpi : p i = 0
    · simp [hpi]
    · exact eval_sign_eq_on_ordConnected hIVT (p i) hU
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
          q.coeff 0 = (C (q.coeff 0)).eval l := eval_C.symm
          _ = q.eval l := congrArg (fun f : K[X] => f.eval l) hConst.symm
          _ = 0 := hlRoot
        exact hq (hConst.trans (by rw [hc, C_0]))
      have hn : ∀ z ∈ Ioo l r, ¬q.IsRoot z := by
        intro z hz hRoot
        rcases lt_trichotomy z x with hlt | rfl | hgt
        · exact hz.1.not_ge (hmax z ((hMem z).mpr hRoot) hlt)
        · exact hx hRoot
        · exact hz.2.not_ge (hmin z ((hMem z).mpr hRoot) hgt)
      obtain ⟨y, hy, hdRoot⟩ := exists_isRoot_derivative_between_consecutive hIVT hq
        (hlx.trans hxr) hlRoot hrRoot hn
      exact ⟨y, Or.inr (Or.inr (Or.inr ⟨hd, hdRoot⟩)), hSigns ordConnected_Ioo hn ⟨hlx, hxr⟩ hy⟩
    · refine ⟨B, Or.inr (Or.inl rfl), ?_⟩
      refine hSigns (U := Ici (min x B)) ordConnected_Ici (fun z hz hRoot => ?_)
        (mem_Ici.mpr (min_le_left x B)) (mem_Ici.mpr (min_le_right x B))
      rcases le_total x B with h | h
      · have hxz : x ≤ z := by simpa only [mem_Ici, min_eq_left h] using hz
        rcases lt_or_eq_of_le hxz with hlt | rfl
        · exact hRight ⟨z, (hMem z).mpr hRoot, hlt⟩
        · exact hx hRoot
      · have hBz : B ≤ z := by simpa only [mem_Ici, min_eq_right h] using hz
        exact (abs_lt.mp (hBound z hRoot)).2.not_ge hBz
  · refine ⟨-B, Or.inl rfl, ?_⟩
    refine hSigns (U := Iic (max x (-B))) ordConnected_Iic (fun z hz hRoot => ?_)
      (mem_Iic.mpr (le_max_left x (-B))) (mem_Iic.mpr (le_max_right x (-B)))
    rcases le_total x (-B) with h | h
    · have hzB : z ≤ -B := by simpa only [mem_Iic, max_eq_right h] using hz
      exact (abs_lt.mp (hBound z hRoot)).1.not_ge hzB
    · have hzx : z ≤ x := by simpa only [mem_Iic, max_eq_left h] using hz
      rcases lt_or_eq_of_le hzx with hlt | rfl
      · exact hLeft ⟨z, (hMem z).mpr hRoot, hlt⟩
      · exact hx hRoot

/-- Coefficient-polynomial sampling works over any ordered field with the
polynomial intermediate value property. -/
theorem exists_isRoot_matching_sign_sample_coefficients_of_orderedIntermediateValue
    (hIVT : HasOrderedIntermediateValue K) {ι : Type*} (s : Finset ι)
    (p : ι → K[X]) (d : ℕ) (hd : (signProduct s p).natDegree = d) (x : K) :
    ∃ y : K, (signSamplePolynomialScaled (signProduct s p) ((signProduct s p).coeff d ^ 2)
      (signSampleRadiusNumerator (signProduct s p) d)).IsRoot y ∧
      ∀ i ∈ s, SignType.sign ((p i).eval x) = SignType.sign ((p i).eval y) := by
  have hq := signProduct_ne_zero s p
  have ha : (signProduct s p).coeff d ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq
  obtain ⟨y, hy, hsign⟩ := exists_matching_sign_sample_of_orderedIntermediateValue hIVT
    s p (signProduct s p) hq (fun _ hi hne _ hz => isRoot_signProduct s p hi hne hz) _
    (fun z hz => hz.abs_lt_signSampleRadius_of_orderedField hq hd) x
  refine ⟨y, ?_, hsign⟩
  rw [signSamplePolynomialScaled_eq _ (pow_ne_zero 2 ha), IsRoot, eval_mul]
  exact mul_eq_zero.mpr (Or.inr (isRoot_signSamplePolynomial hy))

end Polynomial
