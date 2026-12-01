import LeanOMIN.Chapter1.HermiteRootPartition
import LeanOMIN.Chapter1.RealPolynomialInterpolation

/-!
# Interpolation at the real roots and the upper-half-plane roots

The evaluations of a real coefficient vector at the distinct real roots
and at one representative of each nonreal pair can be chosen independently.
-/

open scoped BigOperators ComplexConjugate Polynomial

namespace LeanOMIN

/-- The distinct nonreal roots with positive imaginary part. -/
noncomputable def upperRoots (p : ℝ[X]) : Finset ℂ :=
  ((complexRoots p).filter (fun z => 0 < z.im)).toFinset

@[simp] theorem mem_upperRoots {p : ℝ[X]} {z : ℂ} :
    z ∈ upperRoots p ↔ z ∈ complexRoots p ∧ 0 < z.im := by
  simp [upperRoots]

/-- A degree-bounded real coefficient vector simultaneously realizes
arbitrary real values and arbitrary values on the upper-half-plane roots. -/
theorem exists_coefficientVector_rootValues (p : ℝ[X])
    (u : ↥p.roots.toFinset → ℝ) (v : ↥(upperRoots p) → ℂ) :
    ∃ c : Fin p.natDegree → ℝ,
      (∀ r : ↥p.roots.toFinset, (∑ i, (c i : ℂ) * (r.val : ℂ) ^ i.val) = (u r : ℂ)) ∧
      (∀ z : ↥(upperRoots p), (∑ i, (c i : ℂ) * z.val ^ i.val) = v z) := by
  classical
  let w (z : ℂ) : ℂ :=
    if h : z.im = 0 ∧ z.re ∈ p.roots.toFinset then (u ⟨z.re, h.2⟩ : ℂ)
    else if h : z ∈ upperRoots p then v ⟨z, h⟩
    else if h : conj z ∈ upperRoots p then conj (v ⟨conj z, h⟩) else 0
  have hReal (r : ↥p.roots.toFinset) : w r.val = (u r : ℂ) := by
    dsimp only [w]
    rw [dif_pos ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re] using r.property⟩]
    rfl
  have hUpper (z : ℂ) (hz : z ∈ upperRoots p) : w z = v ⟨z, hz⟩ := by
    dsimp only [w]
    rw [dif_neg (fun h => (mem_upperRoots.mp hz).2.ne' h.1), dif_pos hz]
  have hLower (z : ℂ) (hz : z ∈ upperRoots p) : w (conj z) = conj (v ⟨z, hz⟩) := by
    have hneg : (conj z).im < 0 := by
      simpa only [Complex.conj_im, neg_neg_iff_pos] using (mem_upperRoots.mp hz).2
    dsimp only [w]
    rw [dif_neg (fun h => hneg.ne h.1), dif_neg (fun h => hneg.not_gt (mem_upperRoots.mp h).2),
      dif_pos (by simpa only [Complex.conj_conj] using hz)]
    congr
    exact Complex.conj_conj _
  have hValues (z : ℂ) (hz : z ∈ (complexRoots p).toFinset) :
      w (conj z) = conj (w z) := by
    have hz' := Multiset.mem_toFinset.mp hz
    rcases lt_trichotomy z.im 0 with hn | he | hp
    · have hU : conj z ∈ upperRoots p := mem_upperRoots.mpr
        ⟨conj_mem_complexRoots hz', by simpa only [Complex.conj_im, neg_pos] using hn⟩
      rw [hUpper _ hU]
      have h := hLower _ hU
      rw [Complex.conj_conj] at h
      rw [h, Complex.conj_conj]
    · have hEq : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr he)
      have hr : z.re ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr
        ((ofReal_mem_complexRoots_iff p z.re).mp (hEq.symm ▸ hz'))
      rw [Complex.conj_eq_iff_im.mpr he, ← hEq, hReal ⟨z.re, hr⟩, Complex.conj_ofReal]
    · have hU : z ∈ upperRoots p := mem_upperRoots.mpr ⟨hz', hp⟩
      rw [hUpper _ hU, hLower _ hU]
  have hCard : (complexRoots p).toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree p)
  obtain ⟨c, hc⟩ := exists_real_coefficient_interpolation (complexRoots p).toFinset w hCard
    (fun z hz => Multiset.mem_toFinset.mpr (conj_mem_complexRoots (Multiset.mem_toFinset.mp hz))) hValues
  refine ⟨c, fun r => ?_, fun z => ?_⟩
  · have hr := (ofReal_mem_complexRoots_iff p r.val).mpr (Multiset.mem_toFinset.mp r.property)
    exact (hc r.val (Multiset.mem_toFinset.mpr hr)).trans (hReal r)
  · exact (hc z.val (Multiset.mem_toFinset.mpr (mem_upperRoots.mp z.property).1)).trans
      (hUpper z.val z.property)

end LeanOMIN
