import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter6.ParametricLimits

open Set Filter Topology

namespace LeanOMIN.OMinStructure

/-- Parameters for which a definable relation holds sufficiently close to
zero on the right form a definable set. -/
theorem definableEventually_rightZero (S : OMinStructure) {X : Type} [RnEncoding X]
    {E : Set (X × ℝ)} (hE : DefinableSetOf S.Definable E) :
    DefinableSetOf S.Definable {x | ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ E} := by
  let m := RnEncoding.dim X
  let e := RnEncoding.equiv (α := X)
  let F : Set (Rn m × ℝ) := {p | (e.symm p.1, p.2) ∈ E}
  have hF : DefinableSetOf S.Definable F := hE
  have hD : DefinableSetOf S.Definable {p : Rn m × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb m) (S.definableIoi 0)
  have hZero : S.DefinableMap (univ : Set (Rn m)) (fun _ => (0 : ℝ)) :=
    S.definable_const _ 0 S.definable_univ
  exact S.definableEventuallyWithinAt hZero hD hF

/-- A unary definable set either contains an interval immediately to the
right of zero or avoids such an interval. -/
theorem eventually_rightZero_mem_or_not_mem (S : OMinStructure) {E : Set ℝ}
    (hE : DefinableSetOf S.Definable E) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ E) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ E := by
  have hF := S.finiteFrontierReal hE
  have hClosed : IsClosed (frontier E \ {0}) := hF.diff.isClosed
  have hAvoid : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ frontier E := by
    have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∉ frontier E \ {0} :=
      hClosed.isOpen_compl.mem_nhds (by simp)
    have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hPos] with t ht ht0
    exact fun h => ht ⟨h, ht0.ne'⟩
  obtain ⟨r, hr, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hAvoid
  have hDisj : Disjoint (Ioo (0 : ℝ) r) (frontier E) :=
    disjoint_left.mpr fun _ ht => hR ht
  rcases isPreconnected_subset_or_subset_compl_of_disjoint_frontier isPreconnected_Ioo hDisj with h | h
  · exact Or.inl (mem_of_superset (Ioo_mem_nhdsGT hr) h)
  · exact Or.inr (mem_of_superset (Ioo_mem_nhdsGT hr) h)

private theorem definable_rightZero_radii (S : OMinStructure) {E : Set (ℝ × ℝ)}
    (hE : DefinableSetOf S.Definable E) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | 0 < p.2 ∧ ∀ t ∈ Ioo 0 p.2, (p.1, t) ∈ E} := by
  let P := (ℝ × ℝ) × ℝ
  have hPos : DefinableSetOf S.Definable {p : P | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb 2) (S.definableIoi 0)
  have hLt : DefinableSetOf S.Definable {p : P | p.2 < p.1.2} :=
    S.definable_lt_coordinates (2 : Fin 3) 1
  let keep : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  have hPair : DefinableSetOf S.Definable {p : P | (p.1.1, p.2) ∈ E} :=
    S.definable_preimage_coordinateEmbedding keep hE
  let bad (p : ℝ × ℝ) (t : ℝ) := 0 < t ∧ t < p.2 ∧ (p.1, t) ∉ E
  have hBad : DefinableSetOf S.Definable {p : ℝ × ℝ | ∃ t, bad p t} :=
    S.definable_existsLast (P := bad) (S.definable_inter hPos (S.definable_inter hLt (S.definable_compl hPair)))
  have hPositive : DefinableSetOf S.Definable {p : ℝ × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb 1) (S.definableIoi 0)
  have hGood : DefinableSetOf S.Definable
      ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | ∃ t, bad p t}ᶜ) :=
    S.definable_inter hPositive (S.definable_compl hBad)
  convert hGood using 1
  ext ⟨x, r⟩
  change (0 < r ∧ ∀ t ∈ Ioo 0 r, (x, t) ∈ E) ↔ 0 < r ∧ ¬ ∃ t, bad (x, r) t
  simp only [bad, not_exists, not_and, not_not, mem_Ioo, and_imp]

/-- A positive definable function has a positive uniform lower bound on
some nonempty open subinterval of its domain. -/
theorem exists_Ioo_const_lt_of_definable_pos (S : OMinStructure) {a b : ℝ}
    (hab : a < b) {ρ : ℝ → ℝ} (hρ : S.DefinableMap (Ioo a b) ρ) (hPos : ∀ x ∈ Ioo a b, 0 < ρ x) :
    ∃ c d r : ℝ, c < d ∧ 0 < r ∧ Ioo c d ⊆ Ioo a b ∧ ∀ x ∈ Ioo c d, r < ρ x := by
  obtain ⟨u, v, huv, hSub, hCont, _⟩ := coste22_exists_continuous_const_or_strictMonotoneOn_Ioo hab hρ
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr huv
  have hPosX := hPos x (hSub hx)
  have hAt : ContinuousAt ρ x := hCont.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hρNear : ∀ᶠ y in 𝓝 x, ρ x / 2 < ρ y := hAt.eventually (Ioi_mem_nhds (half_lt_self hPosX))
  have hBoth : {y | y ∈ Ioo u v ∧ ρ x / 2 < ρ y} ∈ 𝓝 x :=
    inter_mem (isOpen_Ioo.mem_nhds hx) hρNear
  obtain ⟨c, d, hcd, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hBoth
  exact ⟨c, d, ρ x / 2, hcd.1.trans hcd.2, half_pos hPosX, fun y hy => hSub (hI hy).1,
    fun y hy => (hI hy).2⟩

/-- A definable right-germ condition on every point of an open interval
holds uniformly in the second coordinate on a smaller open interval. -/
theorem exists_Ioo_prod_subset_of_eventually_rightZero (S : OMinStructure)
    {a b : ℝ} (hab : a < b) {E : Set (ℝ × ℝ)} (hE : DefinableSetOf S.Definable E)
    (hNear : ∀ x ∈ Ioo a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ E) :
    ∃ c d r : ℝ, c < d ∧ 0 < r ∧ Ioo c d ⊆ Ioo a b ∧ Ioo c d ×ˢ Ioo 0 r ⊆ E := by
  have hExists (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r, (x, t) ∈ E :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hNear x hx)
  obtain ⟨ρ, hρ, hMaps⟩ := S.definableChoiceOn (S.definableIoo a b) (definable_rightZero_radii S hE) hExists
  obtain ⟨c, d, r, hcd, hr, hSub, hLt⟩ :=
    S.exists_Ioo_const_lt_of_definable_pos hab hρ (fun x hx => (hMaps x hx).1)
  refine ⟨c, d, r, hcd, hr, hSub, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  exact (hMaps y (hSub hy)).2 t ⟨ht.1, ht.2.trans (hLt y hy)⟩

/-- A definable set with finite horizontal fibers has an eventual right-germ
condition at only finitely many base points. -/
theorem finite_eventually_rightZero_of_finite_horizontal_fibers (S : OMinStructure)
    {E : Set (ℝ × ℝ)} (hE : DefinableSetOf S.Definable E)
    (hFinite : ∀ t > 0, {x : ℝ | (x, t) ∈ E}.Finite) :
    {x : ℝ | ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ E}.Finite := by
  rcases S.definableSubsetRealFiniteOrContainsIoo (S.definableEventually_rightZero hE) with h | ⟨a, b, hab, h⟩
  · exact h
  obtain ⟨c, d, r, hcd, hr, _, hSub⟩ :=
    S.exists_Ioo_prod_subset_of_eventually_rightZero hab hE (fun _ hx => h hx)
  have ht : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr, half_lt_self hr⟩
  exact ((Ioo_infinite hcd).not_finite ((hFinite _ ht.1).subset (fun _ hx => hSub ⟨hx, ht⟩))).elim

end LeanOMIN.OMinStructure
