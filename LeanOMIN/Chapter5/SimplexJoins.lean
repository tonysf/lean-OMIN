import LeanOMIN.Chapter4.SimplexFaces
import Mathlib.Analysis.Convex.Join

open Set BigOperators

namespace LeanOMIN

private theorem simplex_weights_eq {n : ℕ} {s : Finset (Rn n)}
    (hs : AffineIndependent ℝ ((↑) : s → Rn n)) {w v : Rn n → ℝ}
    (hw : ∑ x ∈ s, w x = 1) (hv : ∑ x ∈ s, v x = 1)
    (he : ∑ x ∈ s, w x • x = ∑ x ∈ s, v x • x) :
    ∀ x ∈ s, w x = v x := by
  classical
  let w' (x : s) := w x.val
  let v' (x : s) := v x.val
  have hw' : ∑ x : s, w' x = 1 := by
    change ∑ x ∈ s.attach, w x.val = 1
    rwa [Finset.sum_attach]
  have hv' : ∑ x : s, v' x = 1 := by
    change ∑ x ∈ s.attach, v x.val = 1
    rwa [Finset.sum_attach]
  have he' : (Finset.univ : Finset s).affineCombination ℝ Subtype.val w' =
      (Finset.univ : Finset s).affineCombination ℝ Subtype.val v' := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw',
      Finset.affineCombination_eq_linear_combination _ _ _ hv']
    change (∑ x ∈ s.attach, w x.val • x.val) = ∑ x ∈ s.attach, v x.val • x.val
    rwa [Finset.sum_attach s (fun x => w x • x), Finset.sum_attach s (fun x => v x • x)]
  exact fun x hx => (hs.affineCombination_eq_iff_eq hw' hv').mp he' ⟨x, hx⟩ (Finset.mem_univ _)

/-- The open segments joining opposite faces of a simplex are disjoint.
Each such interior point has a unique pair of endpoints and segment parameter. -/
theorem simplex_join_coordinates_unique {n : ℕ} {s l u : Finset (Rn n)}
    (hs : AffineIndependent ℝ ((↑) : s → Rn n)) (hlu : Disjoint l u) (hUnion : l ∪ u = s)
    {x x' y y' : Rn n} {t t' : ℝ}
    (hx : x ∈ convexHull ℝ (l : Set (Rn n))) (hx' : x' ∈ convexHull ℝ (l : Set (Rn n)))
    (hy : y ∈ convexHull ℝ (u : Set (Rn n))) (hy' : y' ∈ convexHull ℝ (u : Set (Rn n)))
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (he : conePoint x t y = conePoint x' t' y') : t = t' ∧ x = x' ∧ y = y' := by
  classical
  obtain ⟨p, _, hp, hpx⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨p', _, hp', hpx'⟩ := Finset.mem_convexHull'.mp hx'
  obtain ⟨q, _, hq, hqy⟩ := Finset.mem_convexHull'.mp hy
  obtain ⟨q', _, hq', hqy'⟩ := Finset.mem_convexHull'.mp hy'
  let w (a : ℝ) (f g : Rn n → ℝ) (z : Rn n) := if z ∈ l then (1 - a) * f z else a * g z
  have hl (a : ℝ) (f g : Rn n → ℝ) {z : Rn n} (hz : z ∈ l) :
      w a f g z = (1 - a) * f z := if_pos hz
  have hu (a : ℝ) (f g : Rn n → ℝ) {z : Rn n} (hz : z ∈ u) :
      w a f g z = a * g z := if_neg (fun h => Finset.disjoint_left.mp hlu h hz)
  have hSum (a : ℝ) (f g : Rn n → ℝ) (hf : ∑ z ∈ l, f z = 1) (hg : ∑ z ∈ u, g z = 1) :
      ∑ z ∈ s, w a f g z = 1 := by
    rw [← hUnion, Finset.sum_union hlu, Finset.sum_congr rfl (fun _ hz => hl a f g hz),
      Finset.sum_congr rfl (fun _ hz => hu a f g hz), ← Finset.mul_sum, ← Finset.mul_sum,
      hf, hg, mul_one, mul_one, sub_add_cancel]
  have hPoint (a : ℝ) (f g : Rn n → ℝ) {v₁ v₂ : Rn n}
      (hf : ∑ z ∈ l, f z • z = v₁) (hg : ∑ z ∈ u, g z • z = v₂) :
      ∑ z ∈ s, w a f g z • z = conePoint v₁ a v₂ := by
    rw [← hUnion, Finset.sum_union hlu, conePoint_eq_combo, ← hf, ← hg,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun _ hz => by rw [hl a f g hz, mul_smul])
    · exact Finset.sum_congr rfl (fun _ hz => by rw [hu a f g hz, mul_smul])
  have hW := simplex_weights_eq hs (hSum t p q hp hq) (hSum t' p' q' hp' hq')
    ((hPoint t p q hpx hqy).trans (he.trans (hPoint t' p' q' hpx' hqy').symm))
  have htu : ∀ z ∈ u, t * q z = t' * q' z := fun z hz => by
    simpa only [hu t p q hz, hu t' p' q' hz] using hW z (hUnion ▸ Finset.mem_union_right l hz)
  have htEq : t = t' := by
    calc
      t = ∑ z ∈ u, t * q z := by rw [← Finset.mul_sum, hq, mul_one]
      _ = ∑ z ∈ u, t' * q' z := Finset.sum_congr rfl htu
      _ = t' := by rw [← Finset.mul_sum, hq', mul_one]
  refine ⟨htEq, ?_, ?_⟩
  · rw [← hpx, ← hpx']
    apply Finset.sum_congr rfl
    intro z hz
    have hz' := hW z (hUnion ▸ Finset.mem_union_left u hz)
    rw [hl t p q hz, hl t' p' q' hz, ← htEq] at hz'
    rw [mul_left_cancel₀ (sub_ne_zero.mpr ht.2.ne') hz']
  · rw [← hqy, ← hqy']
    apply Finset.sum_congr rfl
    intro z hz
    have hqEq : t' * q z = t' * q' z := by simpa only [htEq] using htu z hz
    rw [mul_left_cancel₀ ht'.1.ne' hqEq]

end LeanOMIN
