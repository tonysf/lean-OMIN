import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Chapter2.MonotonicitySubdivision
import LeanOMIN.Chapter2.VerticalContinuity
import LeanOMIN.Ominimal.MapOperations

open Set

namespace LeanOMIN

/-- The first monotonicity gap begins at the left endpoint of the original interval. -/
theorem exists_initialContinuousMonotoneInterval {S : OMinStructure}
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : S.DefinableMap (Ioo a b) g) :
    ∃ r ∈ Ioc a b, ContinuousOn g (Ioo a r) ∧
      (MonotoneOn g (Ioo a r) ∨ AntitoneOn g (Ioo a r)) := by
  obtain ⟨D, hD⟩ := exists_monotonicitySubdivision hab hg
  let i : Fin (D.n + 1) := 0
  let r := D.point i.succ
  have hgap : D.gap i = Ioo a r := by
    simp [i, r, RealSubdivision.gap, D.point_zero]
  have hleft : a < r := nonempty_Ioo.mp (hgap ▸ D.gap_nonempty i)
  have hright : r ≤ b := by
    rw [← D.point_last]
    exact D.point.monotone (Fin.le_last _)
  refine ⟨r, ⟨hleft, hright⟩, ?_⟩
  rw [← hgap]
  refine ⟨(hD i).1, ?_⟩
  rcases (hD i).2 with hmono | hanti | hconst
  · exact Or.inl hmono.monotoneOn
  · exact Or.inr hanti.antitoneOn
  · exact Or.inl fun x hx y hy _ => (hconst ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).le

namespace OMinStructure

/-- Pull back a definable map on a product to a fixed base point. -/
theorem definableVerticalSlice (S : OMinStructure) {m : ℕ} {U : Set (Rn m)}
    {J : Set ℝ} {f : Rn m × ℝ → ℝ} (hJ : DefinableSetOf S.Definable J)
    (hf : S.DefinableMap (U ×ˢ J) f) {x : Rn m} (hx : x ∈ U) :
    S.DefinableMap J (fun t => f (x, t)) := by
  have hconst : S.DefinableMap J (fun _ => x) := S.definable_const J x hJ
  have hid : S.DefinableMap (Set.univ : Set ℝ) (fun t => t) := by
    simpa only [one_mul, add_zero] using S.definableRealAffine 1 0
  have hrestrict := S.definable_restrict (Set.subset_univ J) hJ hid
  exact S.definable_comp (S.definableMap_prodMk hconst hrestrict) hf (fun _ ht => ⟨hx, ht⟩)

private theorem definable_existsFiberComparison (S : OMinStructure) {m : ℕ}
    {A : Set (Rn m × ℝ)} {K : Set (ℝ × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hK : DefinableSetOf S.Definable K) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | ∃ u : ℝ, (p.1, u) ∈ A ∧ (p.2, u) ∈ K} := by
  let T := (Rn m × ℝ) × ℝ
  have hx : S.DefinableMap (Set.univ : Set T) (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb 1).trans (Fin.castAddEmb 1))
      S.definable_univ
  have hv : S.DefinableMap (Set.univ : Set T) (fun p => p.1.2) :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.last m))
  have hu : S.DefinableMap (Set.univ : Set T) (fun p => p.2) :=
    S.definableCoordinateEval (Fin.last (m + 1))
  have hFiber : DefinableSetOf S.Definable {p : T | (p.1.1, p.2) ∈ A} := by
    simpa only [Set.mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hx hu) hA
  have hCmp : DefinableSetOf S.Definable {p : T | (p.1.2, p.2) ∈ K} := by
    simpa only [Set.mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hv hu) hK
  exact S.definable_existsLast (S.definable_inter hFiber hCmp)

/-- The supremum of a definable family of nonempty bounded-above real fibers is definable. -/
theorem definableFiberSup (S : OMinStructure) {m : ℕ}
    {A : Set (Rn m × ℝ)} {U : Set (Rn m)} (hA : DefinableSetOf S.Definable A)
    (hU : S.Definable U) (hne : ∀ x ∈ U, {t : ℝ | (x, t) ∈ A}.Nonempty)
    (hbdd : ∀ x ∈ U, BddAbove {t : ℝ | (x, t) ∈ A}) :
    S.DefinableMap U (fun x => sSup {t : ℝ | (x, t) ∈ A}) := by
  let T := Rn m × ℝ
  let bounded := {p : T | p.2 ∈ upperBounds {u : ℝ | (p.1, u) ∈ A}}
  have hNotUpper := S.definable_existsFiberComparison hA S.definable_lt
  have hUpper : DefinableSetOf S.Definable bounded := by
    change S.Definable (encodeSet T bounded)
    convert S.definable_compl hNotUpper using 1
    ext z
    let p := (RnEncoding.equiv (α := T)).symm z
    change (∀ u : ℝ, (p.1, u) ∈ A → u ≤ p.2) ↔ ¬ ∃ u : ℝ, (p.1, u) ∈ A ∧ p.2 < u
    simp only [not_exists, not_and, not_lt]
  have hReverse : DefinableSetOf S.Definable {q : ℝ × ℝ | q.2 < q.1} :=
    S.definable_lt_coordinates (1 : Fin 2) 0
  have hSmaller := S.definable_existsFiberComparison hUpper hReverse
  have hBase : DefinableSetOf S.Definable {p : T | p.1 ∈ U} :=
    S.definable_preimage_coordinateEmbedding (Fin.castAddEmb 1) hU
  have hLUB (x : Rn m) (hx : x ∈ U) : IsLUB {t : ℝ | (x, t) ∈ A}
      (sSup {t : ℝ | (x, t) ∈ A}) := isLUB_csSup (hne x hx) (hbdd x hx)
  change S.Definable (encodeSet T (rawGraph U _))
  convert S.definable_inter hBase (S.definable_inter hUpper (S.definable_compl hSmaller)) using 1
  ext z
  let p := (RnEncoding.equiv (α := T)).symm z
  change (p.1 ∈ U ∧ p.2 = sSup {u : ℝ | (p.1, u) ∈ A}) ↔
    p.1 ∈ U ∧ p ∈ bounded ∧ ¬ ∃ u : ℝ, (p.1, u) ∈ bounded ∧ u < p.2
  apply and_congr_right
  intro hx
  constructor
  · intro hp
    constructor
    · change p.2 ∈ upperBounds {u : ℝ | (p.1, u) ∈ A}
      rw [hp]
      exact (hLUB p.1 hx).1
    · rintro ⟨u, hu, hlt⟩
      rw [hp] at hlt
      exact (not_lt_of_ge ((hLUB p.1 hx).2 hu)) hlt
  · rintro ⟨hp, hnone⟩
    have h : IsLUB {u : ℝ | (p.1, u) ∈ A} p.2 :=
      ⟨hp, fun u hu => le_of_not_gt fun hlt => hnone ⟨u, hu, hlt⟩⟩
    exact h.unique (hLUB p.1 hx)

private def verticalOrderFailure {m : ℕ} (A : Set (Rn m × ℝ))
    (f : Rn m × ℝ → ℝ) (K : Set (ℝ × ℝ)) (p : Rn m × ℝ) : Prop :=
  ∃ s t : ℝ, ((p.1, s) ∈ A ∧ (p.1, t) ∈ A ∧ s < p.2 ∧ t < p.2 ∧ s ≤ t) ∧
    (f (p.1, s), f (p.1, t)) ∈ K

private theorem definable_verticalOrderFailure (S : OMinStructure) {m : ℕ}
    {A : Set (Rn m × ℝ)} {f : Rn m × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f)
    (hK : DefinableSetOf S.Definable K) :
    DefinableSetOf S.Definable {p | verticalOrderFailure A f K p} := by
  let T := ((Rn m × ℝ) × ℝ) × ℝ
  let x (p : T) := p.1.1.1
  let r (p : T) := p.1.1.2
  let s (p : T) := p.1.2
  let t (p : T) := p.2
  let iR := Fin.castAdd 2 (Fin.last m)
  let iS := Fin.castAdd 1 (Fin.last (m + 1))
  let iT := Fin.last (m + 2)
  have hx : S.DefinableMap (Set.univ : Set T) x :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 3) S.definable_univ
  have hs : S.DefinableMap (Set.univ : Set T) s := S.definableCoordinateEval iS
  have ht : S.DefinableMap (Set.univ : Set T) t := S.definableCoordinateEval iT
  have hxs := S.definableMap_prodMk hx hs
  have hxt := S.definableMap_prodMk hx ht
  have hsA : DefinableSetOf S.Definable {p : T | (x p, s p) ∈ A} := by
    simpa only [Set.mem_univ, true_and] using S.definable_preimageOn hxs hA
  have htA : DefinableSetOf S.Definable {p : T | (x p, t p) ∈ A} := by
    simpa only [Set.mem_univ, true_and] using S.definable_preimageOn hxt hA
  have hst : DefinableSetOf S.Definable {p : T | s p ≤ t p} := by
    have h : DefinableSetOf S.Definable {p : T | ¬ t p < s p} :=
      S.definable_compl (S.definable_lt_coordinates iT iS)
    simpa only [not_lt] using h
  let D := {p : T | (x p, s p) ∈ A ∧ (x p, t p) ∈ A ∧ s p < r p ∧ t p < r p ∧ s p ≤ t p}
  have hD : DefinableSetOf S.Definable D :=
    S.definable_inter hsA (S.definable_inter htA (S.definable_inter
      (S.definable_lt_coordinates iS iR) (S.definable_inter (S.definable_lt_coordinates iT iR) hst)))
  have hfs : S.DefinableMap D (fun p => f (x p, s p)) :=
    S.definable_comp (S.definable_restrict (Set.subset_univ D) hD hxs) hf (fun _ hp => hp.1)
  have hft : S.DefinableMap D (fun p => f (x p, t p)) :=
    S.definable_comp (S.definable_restrict (Set.subset_univ D) hD hxt) hf (fun _ hp => hp.2.1)
  have hbad := S.definable_preimageOn (S.definableMap_prodMk hfs hft) hK
  have hproj : DefinableSetOf S.Definable {p : (Rn m × ℝ) × ℝ | ∃ u : ℝ,
      ((p.1.1, p.2) ∈ A ∧ (p.1.1, u) ∈ A ∧ p.2 < p.1.2 ∧ u < p.1.2 ∧ p.2 ≤ u) ∧
        (f (p.1.1, p.2), f (p.1.1, u)) ∈ K} := S.definable_existsLast hbad
  exact S.definable_existsLast hproj

private theorem not_verticalOrderFailure_iff {m : ℕ} {U : Set (Rn m)}
    {a b : ℝ} {f : Rn m × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    {p : Rn m × ℝ} (hx : p.1 ∈ U) (hr : p.2 ≤ b) :
    (¬ verticalOrderFailure (U ×ˢ Ioo a b) f K p) ↔
      ∀ ⦃s : ℝ⦄, s ∈ Ioo a p.2 → ∀ ⦃t : ℝ⦄, t ∈ Ioo a p.2 → s ≤ t →
        (f (p.1, s), f (p.1, t)) ∉ K := by
  constructor
  · intro hn s hs t ht hst hK
    exact hn ⟨s, t, ⟨⟨hx, hs.1, hs.2.trans_le hr⟩,
      ⟨hx, ht.1, ht.2.trans_le hr⟩, hs.2, ht.2, hst⟩, hK⟩
  · intro h
    rintro ⟨s, t, ⟨hs, ht, hsr, htr, hst⟩, hK⟩
    exact h ⟨hs.2.1, hsr⟩ ⟨ht.2.1, htr⟩ hst hK

/-- Select the supremal endpoint of the intervals of vertical continuity and monotonicity,
given definability of the vertical continuity interval relation. -/
theorem exists_definableVerticalEndpoint_of_continuityIntervals
    (S : OMinStructure) {m : ℕ} {U : Set (Rn m)} {a b : ℝ} {f : Rn m × ℝ → ℝ}
    (hU : S.Definable U) (hab : a < b) (hf : S.DefinableMap (U ×ˢ Ioo a b) f)
    (hCont : DefinableSetOf S.Definable {p : Rn m × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioc a b ∧
      ContinuousOn (fun t => f (p.1, t)) (Ioo a p.2)}) :
    ∃ endpoint : Rn m → ℝ, S.DefinableMap U endpoint ∧
      ∀ x ∈ U, a < endpoint x ∧ endpoint x ≤ b ∧
        ∀ c ∈ Ioo a (endpoint x), ContinuousOn (fun t => f (x, t)) (Ioo a c) ∧
          (MonotoneOn (fun t => f (x, t)) (Ioo a c) ∨
            AntitoneOn (fun t => f (x, t)) (Ioo a c)) := by
  let A := U ×ˢ Ioo a b
  let Kdec := {p : ℝ × ℝ | p.2 < p.1}
  let Kinc := {p : ℝ × ℝ | p.1 < p.2}
  let Candidates := {p : Rn m × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioc a b ∧
    ContinuousOn (fun t => f (p.1, t)) (Ioo a p.2) ∧
    (MonotoneOn (fun t => f (p.1, t)) (Ioo a p.2) ∨ AntitoneOn (fun t => f (p.1, t)) (Ioo a p.2))}
  have hA : DefinableSetOf S.Definable A := S.definable_prod hU (S.definableIoo a b)
  have hDec : DefinableSetOf S.Definable Kdec := S.definable_lt_coordinates (1 : Fin 2) 0
  have hInc : DefinableSetOf S.Definable Kinc := S.definable_lt
  have hMonoBad := S.definable_verticalOrderFailure hA hf hDec
  have hAntiBad := S.definable_verticalOrderFailure hA hf hInc
  have hMono {p : Rn m × ℝ} (hx : p.1 ∈ U) (hr : p.2 ≤ b) :
      (¬ verticalOrderFailure A f Kdec p) ↔ MonotoneOn (fun t => f (p.1, t)) (Ioo a p.2) := by
    rw [not_verticalOrderFailure_iff hx hr]
    simp only [Kdec, Set.mem_setOf_eq, not_lt, MonotoneOn]
  have hAnti {p : Rn m × ℝ} (hx : p.1 ∈ U) (hr : p.2 ≤ b) :
      (¬ verticalOrderFailure A f Kinc p) ↔ AntitoneOn (fun t => f (p.1, t)) (Ioo a p.2) := by
    rw [not_verticalOrderFailure_iff hx hr]
    simp only [Kinc, Set.mem_setOf_eq, not_lt, AntitoneOn]
  have hCandidates : DefinableSetOf S.Definable Candidates := by
    change S.Definable (encodeSet (Rn m × ℝ) Candidates)
    convert S.definable_inter hCont
      (S.definable_union (S.definable_compl hMonoBad) (S.definable_compl hAntiBad)) using 1
    ext z
    let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
    change p ∈ Candidates ↔
      (p.1 ∈ U ∧ p.2 ∈ Ioc a b ∧ ContinuousOn (fun t => f (p.1, t)) (Ioo a p.2)) ∧
        (¬ verticalOrderFailure A f Kdec p ∨ ¬ verticalOrderFailure A f Kinc p)
    constructor
    · rintro ⟨hx, hr, hc, ho⟩
      exact ⟨⟨hx, hr, hc⟩, ho.imp (hMono hx hr.2).mpr (hAnti hx hr.2).mpr⟩
    · rintro ⟨⟨hx, hr, hc⟩, ho⟩
      exact ⟨hx, hr, hc, ho.imp (hMono hx hr.2).mp (hAnti hx hr.2).mp⟩
  let C (x : Rn m) : Set ℝ := {r | (x, r) ∈ Candidates}
  have hne (x : Rn m) (hx : x ∈ U) : (C x).Nonempty := by
    obtain ⟨r, hr, hc, hm⟩ :=
      exists_initialContinuousMonotoneInterval hab (S.definableVerticalSlice (S.definableIoo a b) hf hx)
    exact ⟨r, hx, hr, hc, hm⟩
  have hbdd (x : Rn m) : BddAbove (C x) :=
    ⟨b, fun _ hr => hr.2.1.2⟩
  let endpoint (x : Rn m) := sSup (C x)
  refine ⟨endpoint, S.definableFiberSup hCandidates hU hne (fun x _ => hbdd x), ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := hne x hx
  refine ⟨hr.2.1.1.trans_le (le_csSup (hbdd x) hr),
    csSup_le (hne x hx) (fun _ hc => hc.2.1.2), ?_⟩
  intro c hc
  obtain ⟨v, hv, hcv⟩ := exists_lt_of_lt_csSup (hne x hx) hc.2
  have hsub : Ioo a c ⊆ Ioo a v := Ioo_subset_Ioo_right hcv.le
  exact ⟨hv.2.2.1.mono hsub, hv.2.2.2.imp (fun h => h.mono hsub) (fun h => h.mono hsub)⟩

/-- On each vertical slice, every smaller endpoint below a definable upper endpoint
gives an initial interval of continuity and monotonicity. -/
theorem exists_definableVerticalEndpoint
    (S : OMinStructure) [DefinableRealField S] {m : ℕ} {U : Set (Rn m)}
    {a b : ℝ} {f : Rn m × ℝ → ℝ}
    (hU : S.Definable U) (hab : a < b) (hf : S.DefinableMap (U ×ˢ Ioo a b) f) :
    ∃ endpoint : Rn m → ℝ, S.DefinableMap U endpoint ∧
      ∀ x ∈ U, a < endpoint x ∧ endpoint x ≤ b ∧
        ∀ c ∈ Ioo a (endpoint x), ContinuousOn (fun t => f (x, t)) (Ioo a c) ∧
          (MonotoneOn (fun t => f (x, t)) (Ioo a c) ∨
            AntitoneOn (fun t => f (x, t)) (Ioo a c)) :=
  S.exists_definableVerticalEndpoint_of_continuityIntervals hU hab hf
    (S.definableVerticalContinuousOnIoo hU hf)

end OMinStructure

end LeanOMIN
