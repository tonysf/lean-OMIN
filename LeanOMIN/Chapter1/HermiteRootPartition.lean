import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Real roots and conjugate pairs

Complex roots of a real polynomial form a conjugation-stable multiset.
In a sum with conjugation-compatible weights, each nonreal pair contributes
twice the real part of its upper-half-plane representative.
-/

open scoped Polynomial ComplexConjugate

namespace LeanOMIN

/-- Complex roots of a real polynomial with multiplicities. -/
noncomputable def complexRoots (p : ℝ[X]) : Multiset ℂ :=
  (p.map Complex.ofRealHom).roots

theorem map_conj_ofReal_polynomial (p : ℝ[X]) :
    (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
  rw [Polynomial.map_map]
  have h : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    exact Complex.conj_ofReal x
  rw [h]

theorem map_conj_complexRoots (p : ℝ[X]) :
    (complexRoots p).map (starRingEnd ℂ) = complexRoots p := by
  unfold complexRoots
  rw [← (IsAlgClosed.splits (p.map Complex.ofRealHom)).roots_map_of_injective
    (by intro x y he; simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) he),
    map_conj_ofReal_polynomial]

theorem conj_mem_complexRoots {p : ℝ[X]} {z : ℂ} (hz : z ∈ complexRoots p) :
    conj z ∈ complexRoots p := by
  rw [← map_conj_complexRoots]
  exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩

private theorem filter_real_complexRoots (p : ℝ[X]) :
    (complexRoots p).filter (fun z => z.im = 0) = p.roots.map Complex.ofRealHom := by
  classical
  have h (z : ℂ) : (z.im = 0) = (z ∈ Complex.ofRealHom.range) := by
    apply propext
    constructor
    · intro hz
      exact ⟨z.re, Complex.ext rfl (by simpa using hz.symm)⟩
    · rintro ⟨x, rfl⟩
      exact Complex.ofReal_im x
  simpa only [complexRoots, h] using
    (Polynomial.filter_roots_map_range_eq_map_roots (f := Complex.ofRealHom)
      Complex.ofReal_injective p)

theorem ofReal_mem_complexRoots_iff (p : ℝ[X]) (r : ℝ) :
    (r : ℂ) ∈ complexRoots p ↔ r ∈ p.roots := by
  have h : (r : ℂ) ∈ (complexRoots p).filter (fun z => z.im = 0) ↔ (r : ℂ) ∈ complexRoots p := by
    simp
  rw [← h, filter_real_complexRoots, Multiset.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ => Complex.ofReal_injective he ▸ hx, fun hx => ⟨r, hx, rfl⟩⟩

private theorem filter_lower_complexRoots (p : ℝ[X]) :
    (complexRoots p).filter (fun z => z.im < 0) =
      ((complexRoots p).filter (fun z => 0 < z.im)).map (starRingEnd ℂ) := by
  conv_lhs => rw [← map_conj_complexRoots p]
  rw [Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro z _
  change (conj z).im < 0 ↔ 0 < z.im
  simp

/-- The real part of a root sum splits into the real-root contribution
and twice the upper-half-plane contribution. -/
theorem realPart_sum_map_complexRoots (p : ℝ[X]) (f : ℂ → ℂ)
    (hf : ∀ z ∈ complexRoots p, f (conj z) = conj (f z)) :
    ((complexRoots p).map f).sum.re =
      (p.roots.map (fun x : ℝ => (f x).re)).sum +
        2 * ((((complexRoots p).filter (fun z => 0 < z.im)).map f).sum.re) := by
  classical
  let s := complexRoots p
  let a := s.filter (fun z => z.im = 0)
  let b := s.filter (fun z => 0 < z.im)
  let c := s.filter (fun z => z.im < 0)
  have he : s = a + b + c := by
    ext z
    simp only [a, b, c, Multiset.count_add, Multiset.count_filter]
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · simp [hz, hz.ne, hz.not_gt]
    · simp [hz]
    · simp [hz, hz.ne', hz.not_gt]
  have ha : (a.map f).sum.re = (p.roots.map fun x : ℝ => (f x).re).sum := by
    dsimp only [a, s]
    rw [filter_real_complexRoots, Multiset.map_map]
    have h := map_multiset_sum Complex.reAddGroupHom (p.roots.map (f ∘ Complex.ofRealHom))
    rw [Multiset.map_map] at h
    exact h
  have hMap : c.map f = b.map (fun z => conj (f z)) := by
    change ((complexRoots p).filter (fun z => z.im < 0)).map f = _
    rw [filter_lower_complexRoots, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z hz
    exact hf z (Multiset.mem_of_mem_filter hz)
  have hc : (c.map f).sum.re = (b.map f).sum.re := by
    rw [hMap]
    change ((b.map ((starRingEnd ℂ) ∘ f)).sum).re = _
    rw [← Multiset.map_map, ← map_multiset_sum (starRingEnd ℂ)]
    exact Complex.conj_re _
  change (s.map f).sum.re = _
  rw [he]
  simp only [Multiset.map_add, Multiset.sum_add, Complex.add_re, ha, hc]
  rw [two_mul, add_assoc]

end LeanOMIN
