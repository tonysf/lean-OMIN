import LeanOMIN.Chapter6.HorizontalDerivative
import LeanOMIN.Chapter6.RightGerms
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Filter Topology

namespace LeanOMIN.OMinStructure

private theorem definable_real_id (S : OMinStructure) :
    S.DefinableMap (univ : Set ℝ) id := by
  simpa only [one_mul, add_zero, id_eq] using S.definableRealAffine 1 0

private theorem definable_rightFiber (S : OMinStructure) {E : Set (ℝ × ℝ)}
    (hE : DefinableSetOf S.Definable E) (x : ℝ) :
    DefinableSetOf S.Definable {t : ℝ | (x, t) ∈ E} := by
  have hPair := S.definableMap_prodMk (S.definable_const (univ : Set ℝ) x S.definable_univ) (definable_real_id S)
  simpa only [mem_univ, true_and, id_eq] using S.definable_preimageOn hPair hE

/-- In a definable family, away from a finite set of base points the
horizontal derivative exists for all sufficiently small positive parameters. -/
theorem finite_not_eventually_differentiableAt_fst (S : OMinStructure) {a b r : ℝ} (hr : 0 < r)
    {f : ℝ × ℝ → ℝ} (hf : S.DefinableMap (Ioo a b ×ˢ Ioo 0 r) f) :
    {x ∈ Ioo a b | ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun y => f (y, t)) x}.Finite := by
  let U := Ioo a b ×ˢ Ioo 0 r
  have hU : DefinableSetOf S.Definable U := S.definable_prod (S.definableIoo a b) (S.definableIoo 0 r)
  let Good := {p ∈ U | DifferentiableAt ℝ (fun y => f (y, p.2)) p.1}
  have hGood : DefinableSetOf S.Definable Good :=
    S.definableDifferentiableAt_fst hU (isOpen_Ioo.prod isOpen_Ioo) hf
  let Bad := U \ Good
  have hBad : DefinableSetOf S.Definable Bad := S.definable_inter hU (S.definable_compl hGood)
  have hHorizontal (t : ℝ) (_ : 0 < t) : {x : ℝ | (x, t) ∈ Bad}.Finite := by
    by_cases htr : t ∈ Ioo (0 : ℝ) r
    · have hJ : DefinableSetOf S.Definable (Ioo a b) := S.definableIoo a b
      have hSlice : S.DefinableMap (Ioo a b) (fun x => f (x, t)) :=
        S.definable_comp (S.definableMap_prodMk (S.definable_restrict (subset_univ _) hJ (definable_real_id S))
          (S.definable_const _ t hJ)) hf (fun _ hx => ⟨hx, htr⟩)
      refine (S.finite_not_differentiableAt hJ isOpen_Ioo hSlice).subset fun x hx => ?_
      exact ⟨hx.1.1, fun h => hx.2 ⟨hx.1, h⟩⟩
    · apply finite_empty.subset
      exact fun _ hx => (htr (show ( _, t) ∈ U from hx.1).2).elim
  refine (S.finite_eventually_rightZero_of_finite_horizontal_fibers hBad hHorizontal).subset ?_
  rintro x ⟨hx, hFail⟩
  rcases S.eventually_rightZero_mem_or_not_mem (definable_rightFiber S hGood x) with h | h
  · exact (hFail (h.mono fun _ ht => ht.2)).elim
  · exact (h.and (Ioo_mem_nhdsGT hr)).mono fun _ ht => ⟨⟨hx, ht.2⟩, ht.1⟩

private theorem finite_persistent_positive_derivatives (S : OMinStructure) {a b r : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : S.DefinableMap (Ioo a b ×ˢ Ioo 0 r) f)
    (hLim : ∀ x ∈ Ioo a b, Tendsto (fun t => f (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    {x : ℝ | ∃ e > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (x, t) ∈ Ioo a b ×ˢ Ioo 0 r ∧ e < deriv (fun y => f (y, t)) x}.Finite := by
  let U := Ioo a b ×ˢ Ioo 0 r
  let d (p : ℝ × ℝ) := deriv (fun y => f (y, p.2)) p.1
  have hU : DefinableSetOf S.Definable U := S.definable_prod (S.definableIoo a b) (S.definableIoo 0 r)
  have hd : S.DefinableMap U d := S.definableMap_deriv_fst hU (isOpen_Ioo.prod isOpen_Ioo) hf
  let T := (ℝ × ℝ) × ℝ
  let xe : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  let W : Set T := {p | (p.1.1, p.2) ∈ U}
  have hW : DefinableSetOf S.Definable W := S.definable_preimage_coordinateEmbedding xe hU
  have hX : S.DefinableMap (univ : Set T) (fun p => p.1.1) := S.definableCoordinateEval (0 : Fin 3)
  have hT : S.DefinableMap (univ : Set T) (fun p => p.2) := S.definableCoordinateEval (2 : Fin 3)
  have hXt := S.definableMap_prodMk hX hT
  have hEps : S.DefinableMap (univ : Set T) (fun p => p.1.2) := S.definableCoordinateEval (1 : Fin 3)
  have hVal := S.definable_comp (S.definable_restrict (subset_univ W) hW hXt) hd (fun _ hp => hp)
  let E : Set T := {p | (p.1.1, p.2) ∈ U ∧ p.1.2 < d (p.1.1, p.2)}
  have hE : DefinableSetOf S.Definable E :=
    S.definable_lt_of_definableMaps (S.definable_restrict (subset_univ W) hW hEps) hVal
  let test (x e : ℝ) := ∀ᶠ t in 𝓝[>] (0 : ℝ), ((x, e), t) ∈ E
  have hTest : DefinableSetOf S.Definable {p : ℝ × ℝ | test p.1 p.2} := S.definableEventually_rightZero hE
  have hB : DefinableSetOf S.Definable {x : ℝ | ∃ e > 0, test x e} :=
    S.definable_existsPositive (P := test) hTest
  change {x : ℝ | ∃ e > 0, test x e}.Finite
  rcases S.definableSubsetRealFiniteOrContainsIoo hB with h | ⟨l, u, hlu, hInterval⟩
  · exact h
  have hPos : DefinableSetOf S.Definable {p : ℝ × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb 1) (S.definableIoi 0)
  have hRel : DefinableSetOf S.Definable ({p : ℝ × ℝ | 0 < p.2} ∩ {p | test p.1 p.2}) :=
    S.definable_inter hPos hTest
  have hChoose : ∀ x ∈ Ioo l u, ∃ e, (x, e) ∈ {p : ℝ × ℝ | 0 < p.2} ∩ {p | test p.1 p.2} :=
    fun _ hx => hInterval hx
  obtain ⟨ρ, hρ, hR⟩ := S.definableChoiceOn (S.definableIoo l u) hRel hChoose
  obtain ⟨l', u', e, hlu', he, hSub, hLower⟩ :=
    S.exists_Ioo_const_lt_of_definable_pos hlu hρ (fun x hx => (hR x hx).1)
  let G := {p ∈ U | e < d p}
  have hG : DefinableSetOf S.Definable G :=
    S.definable_lt_of_definableMaps (S.definable_const U e hU) hd
  have hNear (x : ℝ) (hx : x ∈ Ioo l' u') : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ G := by
    have h := (hR x (hSub hx)).2
    change ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ U ∧ ρ x < d (x, t) at h
    exact h.mono fun _ ht => ⟨ht.1, (hLower x hx).trans ht.2⟩
  obtain ⟨c, d', δ, hcd, hδ, _, hRect⟩ :=
    S.exists_Ioo_prod_subset_of_eventually_rightZero hlu' hG hNear
  obtain ⟨x₁, hx₁⟩ := nonempty_Ioo.mpr hcd
  obtain ⟨x₂, hx₁₂, hx₂⟩ := exists_between hx₁.2
  have hx₂' : x₂ ∈ Ioo c d' := ⟨hx₁.1.trans hx₁₂, hx₂⟩
  have hArg (x : ℝ) (hx : x ∈ Ioo c d') : x ∈ Ioo a b :=
    (hRect (show (x, δ / 2) ∈ Ioo c d' ×ˢ Ioo 0 δ from ⟨hx, half_pos hδ, half_lt_self hδ⟩)).1.1
  have hLowerBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), e * (x₂ - x₁) ≤ f (x₂, t) - f (x₁, t) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    let g (x : ℝ) := f (x, t)
    have hDeriv (x : ℝ) (hx : x ∈ Ioo c d') : e < deriv g x :=
      (hRect (show (x, t) ∈ Ioo c d' ×ˢ Ioo 0 δ from ⟨hx, ht⟩)).2
    have hDiff (x : ℝ) (hx : x ∈ Ioo c d') : DifferentiableAt ℝ g x :=
      differentiableAt_of_deriv_ne_zero (he.trans (hDeriv x hx)).ne'
    have hClosed : Icc x₁ x₂ ⊆ Ioo c d' := Icc_subset_Ioo hx₁.1 hx₂
    have hCont : ContinuousOn g (Icc x₁ x₂) :=
      fun x hx => (hDiff x (hClosed hx)).continuousAt.continuousWithinAt
    have hInner : DifferentiableOn ℝ g (Ioo x₁ x₂) :=
      fun x hx => (hDiff x (hClosed (Ioo_subset_Icc_self hx))).differentiableWithinAt
    obtain ⟨z, hz, hSlope⟩ := exists_deriv_eq_slope g hx₁₂ hCont hInner
    have hGt := hDeriv z (hClosed (Ioo_subset_Icc_self hz))
    rw [hSlope] at hGt
    exact ((lt_div_iff₀ (sub_pos.mpr hx₁₂)).mp hGt).le
  have hLimSub := (hLim x₂ (hArg x₂ hx₂')).sub (hLim x₁ (hArg x₁ hx₁))
  have hNonpos := ge_of_tendsto hLimSub hLowerBound
  exact (not_le_of_gt (mul_pos he (sub_pos.mpr hx₁₂)) (by simpa only [sub_self] using hNonpos)).elim

/-- If a definable real family converges to zero in its second variable,
the derivatives in the first variable converge to zero at all but finitely
many base points. -/
theorem finite_not_tendsto_deriv_fst_zero (S : OMinStructure) {a b r : ℝ} (hr : 0 < r)
    {f : ℝ × ℝ → ℝ} (hf : S.DefinableMap (Ioo a b ×ˢ Ioo 0 r) f)
    (hLim : ∀ x ∈ Ioo a b, Tendsto (fun t => f (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    {x ∈ Ioo a b | ¬ Tendsto (fun t => deriv (fun y => f (y, t)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))}.Finite := by
  let U := Ioo a b ×ˢ Ioo 0 r
  let d (p : ℝ × ℝ) := deriv (fun y => f (y, p.2)) p.1
  have hU : DefinableSetOf S.Definable U := S.definable_prod (S.definableIoo a b) (S.definableIoo 0 r)
  have hd : S.DefinableMap U d := S.definableMap_deriv_fst hU (isOpen_Ioo.prod isOpen_Ioo) hf
  have hPos := finite_persistent_positive_derivatives S hf hLim
  have hNeg := finite_persistent_positive_derivatives S (definableMap_neg hf) (fun x hx => by
    simpa only [neg_zero] using (hLim x hx).neg)
  refine (hPos.union hNeg).subset ?_
  rintro x ⟨hx, hFail⟩
  have hFailure : ∃ e > 0, ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (d (x, t)) 0 < e := by
    by_contra h
    exact hFail (Metric.tendsto_nhds.mpr fun e he => not_not.mp fun hn => h ⟨e, he, hn⟩)
  obtain ⟨e, he, hFail⟩ := hFailure
  let Close := {p ∈ U | |d p| < e}
  have hAbs := S.definable_comp hd S.definableAbs (mapsTo_univ _ _)
  have hClose : DefinableSetOf S.Definable Close :=
    S.definable_lt_of_definableMaps hAbs (S.definable_const U e hU)
  have hTime : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) r := Ioo_mem_nhdsGT hr
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ U := hTime.mono fun _ ht => ⟨hx, ht⟩
  rcases S.eventually_rightZero_mem_or_not_mem (definable_rightFiber S hClose x) with h | h
  · exact (hFail (h.mono fun _ ht => by simpa only [Real.dist_eq, sub_zero] using ht.2)).elim
  let Pos := {p ∈ U | 0 < d p}
  have hPosDef : DefinableSetOf S.Definable Pos :=
    S.definable_lt_of_definableMaps (S.definable_const U 0 hU) hd
  have hLarge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, t) ∈ U ∧ e ≤ |d (x, t)| :=
    (hDom.and h).mono fun _ ht => ⟨ht.1, le_of_not_gt (fun hl => ht.2 ⟨ht.1, hl⟩)⟩
  rcases S.eventually_rightZero_mem_or_not_mem (definable_rightFiber S hPosDef x) with h | h
  · left
    refine ⟨e / 2, half_pos he, (hLarge.and h).mono ?_⟩
    intro t ht
    exact ⟨ht.1.1, (half_lt_self he).trans_le (by simpa only [abs_of_nonneg ht.2.2.le] using ht.1.2)⟩
  · right
    refine ⟨e / 2, half_pos he, (hLarge.and h).mono ?_⟩
    intro t ht
    have hNonpos : d (x, t) ≤ 0 := le_of_not_gt fun hd => ht.2 ⟨ht.1.1, hd⟩
    have hLt : e / 2 < -d (x, t) := (half_lt_self he).trans_le
      (by simpa only [abs_of_nonpos hNonpos] using ht.1.2)
    exact ⟨ht.1.1, by simpa only [Pi.neg_apply, deriv.fun_neg] using hLt⟩

/-- Away from finitely many base points, differentiation in the first
variable commutes with a definable right limit that is differentiable. -/
theorem exists_finite_deriv_fst_tendsto (S : OMinStructure) {a b r : ℝ} (hr : 0 < r)
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : S.DefinableMap (Ioo a b ×ˢ Ioo 0 r) f) (hg : S.DefinableMap (Ioo a b) g)
    (hDiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hLim : ∀ x ∈ Ioo a b, Tendsto (fun t => f (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (g x))) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ x ∈ Ioo a b, x ∉ B →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun y => f (y, t)) x) ∧
      Tendsto (fun t => deriv (fun y => f (y, t)) x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) := by
  let U := Ioo a b ×ˢ Ioo 0 r
  have hU : DefinableSetOf S.Definable U := S.definable_prod (S.definableIoo a b) (S.definableIoo 0 r)
  let F (p : ℝ × ℝ) := f p - g p.1
  have hFst : S.DefinableMap (univ : Set (ℝ × ℝ)) Prod.fst := S.definableCoordinateEval (0 : Fin 2)
  have hG := S.definable_comp (S.definable_restrict (subset_univ U) hU hFst) hg (fun _ hp => hp.1)
  have hF : S.DefinableMap U F := definableMap_sub hf hG
  have hFZero (x : ℝ) (hx : x ∈ Ioo a b) : Tendsto (fun t => F (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (hLim x hx).sub (tendsto_const_nhds (x := g x))
  have hBadDiff := S.finite_not_eventually_differentiableAt_fst hr hf
  have hBadLimit := S.finite_not_tendsto_deriv_fst_zero hr hF hFZero
  refine ⟨_, hBadDiff.union hBadLimit, ?_⟩
  intro x hx hNot
  have hDf : ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun y => f (y, t)) x :=
    not_not.mp fun h => hNot (Or.inl ⟨hx, h⟩)
  have hDLim : Tendsto (fun t => deriv (fun y => F (y, t)) x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    not_not.mp fun h => hNot (Or.inr ⟨hx, h⟩)
  refine ⟨hDf, ?_⟩
  have hAdd : Tendsto (fun t => deriv (fun y => F (y, t)) x + deriv g x)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) := by
    simpa only [zero_add] using hDLim.add (tendsto_const_nhds (x := deriv g x))
  apply hAdd.congr'
  filter_upwards [hDf] with t ht
  change deriv ((fun y => f (y, t)) - g) x + deriv g x = deriv (fun y => f (y, t)) x
  rw [deriv_sub ht (hDiff x hx), sub_add_cancel]

/-- First-variable derivatives of definable vector-valued maps also
commute with differentiable right limits away from a finite set. -/
theorem exists_finite_deriv_fst_tendsto_vector (S : OMinStructure) {a b r : ℝ} (hr : 0 < r) {n : ℕ}
    {f : ℝ × ℝ → Rn n} {g : ℝ → Rn n}
    (hf : S.DefinableMap (Ioo a b ×ˢ Ioo 0 r) f) (hg : S.DefinableMap (Ioo a b) g)
    (hDiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hLim : ∀ x ∈ Ioo a b, Tendsto (fun t => f (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (g x))) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ x ∈ Ioo a b, x ∉ B →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun y => f (y, t)) x) ∧
      Tendsto (fun t => deriv (fun y => f (y, t)) x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) := by
  classical
  have hScalar (i : Fin n) := S.exists_finite_deriv_fst_tendsto hr
    (S.definableMap_coordinate hf i) (S.definableMap_coordinate hg i)
    (fun x hx => ((hasDerivAt_pi.mp (hDiff x hx).hasDerivAt) i).differentiableAt)
    (fun x hx => tendsto_pi_nhds.mp (hLim x hx) i)
  choose B hB hLocal using hScalar
  refine ⟨⋃ i, B i, finite_iUnion hB, ?_⟩
  intro x hx hNot
  have hAt (i : Fin n) := hLocal i x hx (fun hi => hNot (mem_iUnion_of_mem i hi))
  have hAll : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin n, DifferentiableAt ℝ (fun y => f (y, t) i) x :=
    eventually_all.mpr fun i => (hAt i).1
  refine ⟨hAll.mono (fun _ ht => (hasDerivAt_pi.mpr fun i => (ht i).hasDerivAt).differentiableAt), ?_⟩
  have hCoordinate (i : Fin n) : deriv (fun y => g y i) x = deriv g x i :=
    ((hasDerivAt_pi.mp (hDiff x hx).hasDerivAt) i).deriv
  have hCombined : Tendsto (fun t i => deriv (fun y => f (y, t) i) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) :=
    tendsto_pi_nhds.mpr fun i => hCoordinate i ▸ (hAt i).2
  exact hCombined.congr' (hAll.mono fun _ ht => (deriv_pi ht).symm)

end LeanOMIN.OMinStructure
