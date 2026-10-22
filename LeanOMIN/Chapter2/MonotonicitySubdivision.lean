import LeanOMIN.Chapter2.Coste22Continuity
import LeanOMIN.Chapter2.LocalConstantLocus
import LeanOMIN.Chapter2.StrictMonotoneContinuity
import LeanOMIN.Chapter2.Subdivision
import LeanOMIN.Chapter2.SubdivisionRefinement
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.LocallyConstant.Basic

open Set

namespace LeanOMIN

/-! ### Definable local behavior loci -/

/-- Points in the interior of Coste's local strictly-increasing pattern locus. -/
def localIncreasingLocus (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  interior {x : ℝ | locPattern_mp f a b x}

/-- Points in the interior of Coste's local strictly-decreasing pattern locus. -/
def localDecreasingLocus (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  interior {x : ℝ | locPattern_pm f a b x}

theorem definable_localIncreasingLocus
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable (localIncreasingLocus f a b) :=
  S.definableInteriorReal
    (definable_locPatternMPSet (S := S) (f := f) (a := a) (b := b) hf)

theorem definable_localDecreasingLocus
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable (localDecreasingLocus f a b) :=
  S.definableInteriorReal
    (definable_locPatternPMSet (S := S) (f := f) (a := a) (b := b) hf)

theorem isOpen_localIncreasingLocus {f : ℝ → ℝ} {a b : ℝ} :
    IsOpen (localIncreasingLocus f a b) :=
  isOpen_interior

theorem isOpen_localDecreasingLocus {f : ℝ → ℝ} {a b : ℝ} :
    IsOpen (localDecreasingLocus f a b) :=
  isOpen_interior

theorem locPattern_mp_of_mem_localIncreasingLocus
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ localIncreasingLocus f a b) :
    locPattern_mp f a b x := by
  change x ∈ interior {y : ℝ | locPattern_mp f a b y} at hx
  exact
    (interior_subset :
      interior {y : ℝ | locPattern_mp f a b y} ⊆
        {y : ℝ | locPattern_mp f a b y}) hx

theorem locPattern_pm_of_mem_localDecreasingLocus
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ localDecreasingLocus f a b) :
    locPattern_pm f a b x := by
  change x ∈ interior {y : ℝ | locPattern_pm f a b y} at hx
  exact
    (interior_subset :
      interior {y : ℝ | locPattern_pm f a b y} ⊆
        {y : ℝ | locPattern_pm f a b y}) hx

theorem mem_Ioo_of_mem_localIncreasingLocus
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ localIncreasingLocus f a b) :
    x ∈ Set.Ioo a b :=
  mem_Ioo_of_locPattern (locPattern_mp_of_mem_localIncreasingLocus hx)

theorem mem_Ioo_of_mem_localDecreasingLocus
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ localDecreasingLocus f a b) :
    x ∈ Set.Ioo a b :=
  mem_Ioo_of_locPattern (locPattern_pm_of_mem_localDecreasingLocus hx)

/-- A strictly increasing interval lies in the interior local-increasing locus of every larger
ambient interval. -/
theorem Ioo_subset_localIncreasingLocus_of_strictMonoOn
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ Set.Ioo a b)
    (hmono : StrictMonoOn f (Set.Ioo u v)) :
    Set.Ioo u v ⊆ localIncreasingLocus f a b := by
  intro x hx
  apply mem_interior.2
  refine ⟨Set.Ioo u v, ?_, isOpen_Ioo, hx⟩
  intro y hy
  rcases exists_small_Ioo_around_mem_Ioo hy with ⟨ε, hε, hεsub⟩
  refine ⟨ε, hε, hεsub.trans hsub, ?_, ?_⟩
  · intro z hzε hzy
    exact hmono (hεsub ⟨by linarith, by linarith⟩) hy hzy
  · intro z hyz hzε
    exact hmono hy (hεsub ⟨by linarith, by linarith⟩) hyz

/-- A strictly decreasing interval lies in the interior local-decreasing locus of every larger
ambient interval. -/
theorem Ioo_subset_localDecreasingLocus_of_strictAntiOn
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ Set.Ioo a b)
    (hanti : StrictAntiOn f (Set.Ioo u v)) :
    Set.Ioo u v ⊆ localDecreasingLocus f a b := by
  intro x hx
  apply mem_interior.2
  refine ⟨Set.Ioo u v, ?_, isOpen_Ioo, hx⟩
  intro y hy
  rcases exists_small_Ioo_around_mem_Ioo hy with ⟨ε, hε, hεsub⟩
  refine ⟨ε, hε, hεsub.trans hsub, ?_, ?_⟩
  · intro z hzε hzy
    exact hanti (hεsub ⟨by linarith, by linarith⟩) hy hzy
  · intro z hyz hzε
    exact hanti hy (hεsub ⟨by linarith, by linarith⟩) hyz

/-- Local increasing patterns globalize across an interval. -/
theorem strictMonoOn_of_Ioo_subset_localIncreasingLocus
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ localIncreasingLocus f a b) :
    StrictMonoOn f (Set.Ioo u v) := by
  apply strictMonoOn_of_locPattern_mp
  intro x hx
  exact locPattern_restrict_Ioo
    (locPattern_mp_of_mem_localIncreasingLocus (hsub hx)) hx

/-- Local decreasing patterns globalize across an interval. -/
theorem strictAntiOn_of_Ioo_subset_localDecreasingLocus
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ localDecreasingLocus f a b) :
    StrictAntiOn f (Set.Ioo u v) := by
  apply strictAntiOn_of_locPattern_pm
  intro x hx
  exact locPattern_restrict_Ioo
    (locPattern_pm_of_mem_localDecreasingLocus (hsub hx)) hx

/-- A constant interval lies in the local-constant locus of every larger ambient interval. -/
theorem Ioo_subset_localConstantLocus_of_subsingleton_image
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ Set.Ioo a b)
    (hconst : Set.Subsingleton (f '' Set.Ioo u v)) :
    Set.Ioo u v ⊆ localConstantLocus f a b := by
  intro x hx
  obtain ⟨p, hp⟩ := exists_between hx.1
  obtain ⟨q, hq⟩ := exists_between hx.2
  change LocallyConstantOnIooAt f a b x
  refine ⟨p, q, hsub ⟨hp.1, hp.2.trans hx.2⟩,
    hsub ⟨hx.1.trans hq.1, hq.2⟩, hp.2, hq.1, ?_⟩
  intro t ht
  exact hconst
    ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩, rfl⟩
    ⟨x, hx, rfl⟩

/-- Local constancy globalizes across a connected open interval. -/
theorem subsingleton_image_Ioo_of_subset_localConstantLocus
    {f : ℝ → ℝ} {a b u v : ℝ}
    (hsub : Set.Ioo u v ⊆ localConstantLocus f a b) :
    Set.Subsingleton (f '' Set.Ioo u v) := by
  let g : Set.Ioo u v → ℝ := fun x => f x
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_exists_open g).2
    intro x
    have hxlocal := hsub x.2
    change LocallyConstantOnIooAt f a b x at hxlocal
    rcases hxlocal with ⟨p, q, hp, hq, hpx, hxq, hconst⟩
    let U : Set (Set.Ioo u v) := Subtype.val ⁻¹' Set.Ioo p q
    refine ⟨U, ?_, ⟨hpx, hxq⟩, ?_⟩
    · exact continuous_subtype_val.isOpen_preimage _ isOpen_Ioo
    · intro y hy
      exact hconst y ⟨hy.1, hy.2⟩
  letI : PreconnectedSpace (Set.Ioo u v) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  rintro y ⟨x, hx, rfl⟩ z ⟨w, hw, rfl⟩
  exact hg.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨w, hw⟩

private theorem not_locPattern_mp_and_pm
    {f : ℝ → ℝ} {a b x : ℝ}
    (hinc : locPattern_mp f a b x) (hdec : locPattern_pm f a b x) :
    False := by
  rcases hinc with ⟨ε, hε, -, -, hrightInc⟩
  rcases hdec with ⟨δ, hδ, -, -, hrightDec⟩
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min (by linarith) (by linarith) : x < min (x + ε) (x + δ))
  have hinc' := hrightInc y hxy (hy.trans_le (min_le_left _ _))
  have hdec' := hrightDec y hxy (hy.trans_le (min_le_right _ _))
  exact (lt_asymm hinc' hdec')

private theorem not_locPattern_mp_of_locallyConstantOnIooAt
    {f : ℝ → ℝ} {a b x : ℝ}
    (hinc : locPattern_mp f a b x) (hconst : LocallyConstantOnIooAt f a b x) :
    False := by
  rcases hinc with ⟨ε, hε, -, -, hright⟩
  rcases hconst with ⟨p, q, -, -, hpx, hxq, hconst⟩
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min (by linarith) hxq : x < min (x + ε) q)
  have hyε : y < x + ε := hy.trans_le (min_le_left _ _)
  have hyq : y < q := hy.trans_le (min_le_right _ _)
  have hlt := hright y hxy hyε
  change f x < f y at hlt
  rw [hconst y ⟨hpx.trans hxy, hyq⟩] at hlt
  exact (lt_irrefl (f x)) hlt

private theorem not_locPattern_pm_of_locallyConstantOnIooAt
    {f : ℝ → ℝ} {a b x : ℝ}
    (hdec : locPattern_pm f a b x) (hconst : LocallyConstantOnIooAt f a b x) :
    False := by
  rcases hdec with ⟨ε, hε, -, -, hright⟩
  rcases hconst with ⟨p, q, -, -, hpx, hxq, hconst⟩
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min (by linarith) hxq : x < min (x + ε) q)
  have hyε : y < x + ε := hy.trans_le (min_le_left _ _)
  have hyq : y < q := hy.trans_le (min_le_right _ _)
  have hlt := hright y hxy hyε
  change f y < f x at hlt
  rw [hconst y ⟨hpx.trans hxy, hyq⟩] at hlt
  exact (lt_irrefl (f x)) hlt

theorem disjoint_localIncreasingLocus_localDecreasingLocus
    {f : ℝ → ℝ} {a b : ℝ} :
    Disjoint (localIncreasingLocus f a b) (localDecreasingLocus f a b) := by
  rw [Set.disjoint_left]
  intro x hinc hdec
  exact not_locPattern_mp_and_pm
    (locPattern_mp_of_mem_localIncreasingLocus hinc)
    (locPattern_pm_of_mem_localDecreasingLocus hdec)

theorem disjoint_localIncreasingLocus_localConstantLocus
    {f : ℝ → ℝ} {a b : ℝ} :
    Disjoint (localIncreasingLocus f a b) (localConstantLocus f a b) := by
  rw [Set.disjoint_left]
  intro x hinc hconst
  exact not_locPattern_mp_of_locallyConstantOnIooAt
    (locPattern_mp_of_mem_localIncreasingLocus hinc) hconst

theorem disjoint_localDecreasingLocus_localConstantLocus
    {f : ℝ → ℝ} {a b : ℝ} :
    Disjoint (localDecreasingLocus f a b) (localConstantLocus f a b) := by
  rw [Set.disjoint_left]
  intro x hdec hconst
  exact not_locPattern_pm_of_locallyConstantOnIooAt
    (locPattern_pm_of_mem_localDecreasingLocus hdec) hconst

/-! ### The finite bad-behavior set -/

/-- Points of `(a,b)` which lie in none of the three open local behavior loci. -/
def badBehaviorLocus (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  Set.Ioo a b \
    (localIncreasingLocus f a b ∪
      localDecreasingLocus f a b ∪ localConstantLocus f a b)

theorem definable_badBehaviorLocus
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableSetOf S.Definable (badBehaviorLocus f a b) := by
  have hIoo : S.Definable (encodeSet ℝ (Set.Ioo a b)) := by
    simpa [DefinableSetOf] using S.definableIoo a b
  have hInc : S.Definable (encodeSet ℝ (localIncreasingLocus f a b)) := by
    simpa [DefinableSetOf] using
      (definable_localIncreasingLocus (S := S) hf)
  have hDec : S.Definable (encodeSet ℝ (localDecreasingLocus f a b)) := by
    simpa [DefinableSetOf] using
      (definable_localDecreasingLocus (S := S) hf)
  have hConst : S.Definable (encodeSet ℝ (localConstantLocus f a b)) := by
    simpa [DefinableSetOf] using
      (definable_localConstantLocus (S := S) hf)
  simpa [badBehaviorLocus, DefinableSetOf, diff_eq] using
    S.definable_inter hIoo
      (S.definable_compl (S.definable_union (S.definable_union hInc hDec) hConst))

/-- The complement of the three local behavior loci is finite.  Otherwise it contains an
interval, and Coste 2.2 supplies a smaller interval lying in one of those loci. -/
theorem finite_badBehaviorLocus
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    (badBehaviorLocus f a b).Finite := by
  rcases definable_subset_real_finite_or_contains_Ioo
      (definable_badBehaviorLocus (S := S) hf) with hfinite | ⟨u, v, huv, huvbad⟩
  · exact hfinite
  · exfalso
    have huvambient : Set.Ioo u v ⊆ Set.Ioo a b := fun x hx => (huvbad hx).1
    have hfuv : DefinableMapOf S.Definable (Set.Ioo u v) f :=
      definableMapOf_restrict_Ioo_subset
        (S := S) (f := f) (a := a) (b := b) (u := u) (v := v)
        huvambient hf
    rcases coste22_exists_continuous_const_or_strictMonotoneOn_Ioo
        (S := S) huv hfuv with
      ⟨c, d, hcd, hcdsub, -, hmono | hanti | hconst⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hcd
      have hxbad := huvbad (hcdsub hx)
      have hxinc : x ∈ localIncreasingLocus f a b :=
        Ioo_subset_localIncreasingLocus_of_strictMonoOn
          (hcdsub.trans huvambient) hmono hx
      exact hxbad.2 (Or.inl (Or.inl hxinc))
    · obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hcd
      have hxbad := huvbad (hcdsub hx)
      have hxdec : x ∈ localDecreasingLocus f a b :=
        Ioo_subset_localDecreasingLocus_of_strictAntiOn
          (hcdsub.trans huvambient) hanti hx
      exact hxbad.2 (Or.inl (Or.inr hxdec))
    · obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hcd
      have hxbad := huvbad (hcdsub hx)
      have hxconst : x ∈ localConstantLocus f a b :=
        Ioo_subset_localConstantLocus_of_subsingleton_image
          (hcdsub.trans huvambient) hconst hx
      exact hxbad.2 (Or.inr hxconst)

/-! ### Continuity refinement of a behavior subdivision -/

/-- The three mutually exclusive order behaviors eventually assigned to each subdivision gap. -/
def RealSubdivision.GapOrderBehavior (D : RealSubdivision a b) (f : ℝ → ℝ)
    (i : Fin (D.n + 1)) : Prop :=
  StrictMonoOn f (D.gap i) ∨
    StrictAntiOn f (D.gap i) ∨
    Set.Subsingleton (f '' D.gap i)

/-- Exactly one of the increasing, decreasing, and constant behaviors holds on a gap. -/
def RealSubdivision.GapOrderBehaviorExactlyOne
    (D : RealSubdivision a b) (f : ℝ → ℝ) (i : Fin (D.n + 1)) : Prop :=
  (StrictMonoOn f (D.gap i) ∧
      ¬ StrictAntiOn f (D.gap i) ∧
      ¬ Set.Subsingleton (f '' D.gap i)) ∨
    (¬ StrictMonoOn f (D.gap i) ∧
      StrictAntiOn f (D.gap i) ∧
      ¬ Set.Subsingleton (f '' D.gap i)) ∨
    (¬ StrictMonoOn f (D.gap i) ∧
      ¬ StrictAntiOn f (D.gap i) ∧
      Set.Subsingleton (f '' D.gap i))

theorem RealSubdivision.GapOrderBehaviorExactlyOne.toGapOrderBehavior
    {D : RealSubdivision a b} {f : ℝ → ℝ} {i : Fin (D.n + 1)}
    (h : D.GapOrderBehaviorExactlyOne f i) :
    D.GapOrderBehavior f i := by
  rcases h with hmono | hanti | hconst
  · exact Or.inl hmono.1
  · exact Or.inr (Or.inl hanti.2.1)
  · exact Or.inr (Or.inr hconst.2.2)

/-- A gap covered by the three pairwise-disjoint open behavior loci has exactly one order
behavior. -/
theorem RealSubdivision.gapOrderBehaviorExactlyOne_of_locus_cover
    (D : RealSubdivision a b) (f : ℝ → ℝ) (i : Fin (D.n + 1))
    (hcover :
      D.gap i ⊆
        localIncreasingLocus f a b ∪
          localDecreasingLocus f a b ∪ localConstantLocus f a b) :
    D.GapOrderBehaviorExactlyOne f i := by
  rcases D.gap_subset_exactly_one_of_three i
      isOpen_localIncreasingLocus isOpen_localDecreasingLocus
      (isOpen_localConstantLocus f a b)
      disjoint_localIncreasingLocus_localDecreasingLocus
      disjoint_localIncreasingLocus_localConstantLocus
      disjoint_localDecreasingLocus_localConstantLocus hcover with
    ⟨hinc, hnotDec, hnotConst⟩ |
      ⟨hnotInc, hdec, hnotConst⟩ |
      ⟨hnotInc, hnotDec, hconst⟩
  · refine Or.inl
      ⟨strictMonoOn_of_Ioo_subset_localIncreasingLocus hinc, ?_, ?_⟩
    · intro hanti
      exact hnotDec
        (Ioo_subset_localDecreasingLocus_of_strictAntiOn
          (D.gap_subset_Ioo i) hanti)
    · intro hs
      exact hnotConst
        (Ioo_subset_localConstantLocus_of_subsingleton_image
          (D.gap_subset_Ioo i) hs)
  · refine Or.inr <| Or.inl
      ⟨?_, strictAntiOn_of_Ioo_subset_localDecreasingLocus hdec, ?_⟩
    · intro hmono
      exact hnotInc
        (Ioo_subset_localIncreasingLocus_of_strictMonoOn
          (D.gap_subset_Ioo i) hmono)
    · intro hs
      exact hnotConst
        (Ioo_subset_localConstantLocus_of_subsingleton_image
          (D.gap_subset_Ioo i) hs)
  · refine Or.inr <| Or.inr
      ⟨?_, ?_, subsingleton_image_Ioo_of_subset_localConstantLocus hconst⟩
    · intro hmono
      exact hnotInc
        (Ioo_subset_localIncreasingLocus_of_strictMonoOn
          (D.gap_subset_Ioo i) hmono)
    · intro hanti
      exact hnotDec
        (Ioo_subset_localDecreasingLocus_of_strictAntiOn
          (D.gap_subset_Ioo i) hanti)

/-- On a real subdivision gap, the inclusive three-way behavior statement already forces
exactly one behavior. -/
theorem RealSubdivision.GapOrderBehavior.exactlyOne
    {D : RealSubdivision a b} {f : ℝ → ℝ} {i : Fin (D.n + 1)}
    (h : D.GapOrderBehavior f i) :
    D.GapOrderBehaviorExactlyOne f i := by
  apply D.gapOrderBehaviorExactlyOne_of_locus_cover f i
  rcases h with hmono | hanti | hconst
  · intro x hx
    exact Or.inl (Or.inl
      (Ioo_subset_localIncreasingLocus_of_strictMonoOn
        (D.gap_subset_Ioo i) hmono hx))
  · intro x hx
    exact Or.inl (Or.inr
      (Ioo_subset_localDecreasingLocus_of_strictAntiOn
        (D.gap_subset_Ioo i) hanti hx))
  · intro x hx
    exact Or.inr
      (Ioo_subset_localConstantLocus_of_subsingleton_image
        (D.gap_subset_Ioo i) hconst hx)

/-- The finite bad-behavior locus gives a subdivision on every gap of which `f` has exactly one
of the three possible order behaviors. -/
theorem exists_exactBehaviorSubdivision
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ D : RealSubdivision a b, ∀ i, D.GapOrderBehaviorExactlyOne f i := by
  classical
  let B : Set ℝ := badBehaviorLocus f a b
  have hBfinite : B.Finite := by
    simpa [B] using finite_badBehaviorLocus (S := S) hf
  let F : Finset ℝ := hBfinite.toFinset
  have hFsubset : (F : Set ℝ) ⊆ Set.Ioo a b := by
    intro x hx
    have hxB : x ∈ B := hBfinite.mem_toFinset.1 hx
    exact hxB.1
  let D : RealSubdivision a b := subdivisionOfFinset hab F hFsubset
  refine ⟨D, ?_⟩
  intro i
  have hcover :
      D.gap i ⊆
        localIncreasingLocus f a b ∪
          localDecreasingLocus f a b ∪ localConstantLocus f a b := by
    intro x hx
    by_contra hxgood
    have hxB : x ∈ B := ⟨D.gap_subset_Ioo i hx, hxgood⟩
    have hxF : x ∈ F := hBfinite.mem_toFinset.2 hxB
    have hxbreak : x ∈ (D.breakpoints : Set ℝ) := by
      change x ∈ D.breakpoints
      simp [D, RealSubdivision.breakpoints_subdivisionOfFinset, hxF]
    exact D.not_mem_breakpoints_of_mem_gap i hx hxbreak
  exact D.gapOrderBehaviorExactlyOne_of_locus_cover f i hcover

/-- Inclusive compatibility wrapper for callers which only need one of the three behaviors. -/
theorem exists_behaviorSubdivision
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ D : RealSubdivision a b, ∀ i, D.GapOrderBehavior f i := by
  rcases exists_exactBehaviorSubdivision (S := S) hab hf with ⟨D, hD⟩
  exact ⟨D, fun i => (hD i).toGapOrderBehavior⟩

/-- On a gap which is strict in either direction, retain the finite image-frontier exception set;
on a constant gap, retain nothing. -/
noncomputable def RealSubdivision.gapContinuityExceptionSet
    (D : RealSubdivision a b) (f : ℝ → ℝ) (i : Fin (D.n + 1)) : Set ℝ := by
  classical
  exact if StrictMonoOn f (D.gap i) ∨ StrictAntiOn f (D.gap i) then
    strictMonotoneContinuityExceptionSet
      f (D.point i.castSucc) (D.point i.succ)
  else
    ∅

/-- The union of the finitely many per-gap continuity exception sets. -/
noncomputable def RealSubdivision.continuityExceptionSet
    (D : RealSubdivision a b) (f : ℝ → ℝ) : Set ℝ :=
  ⋃ i, D.gapContinuityExceptionSet f i

theorem RealSubdivision.finite_gapContinuityExceptionSet
    {S : OMinStructure} (D : RealSubdivision a b) {f : ℝ → ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (i : Fin (D.n + 1)) :
    (D.gapContinuityExceptionSet f i).Finite := by
  classical
  have hfgap : DefinableMapOf S.Definable (D.gap i) f :=
    definableMapOf_restrict_Ioo_subset
      (S := S) (f := f) (a := a) (b := b)
      (u := D.point i.castSucc) (v := D.point i.succ)
      (D.gap_subset_Ioo i) hf
  rw [RealSubdivision.gapContinuityExceptionSet]
  split_ifs with hstrict
  · rcases hstrict with hmono | hanti
    · exact finite_strictMonotoneContinuityExceptionSet_of_strictMonoOn hfgap hmono
    · exact finite_strictMonotoneContinuityExceptionSet_of_strictAntiOn hfgap hanti
  · exact Set.finite_empty

theorem RealSubdivision.finite_continuityExceptionSet
    {S : OMinStructure} (D : RealSubdivision a b) {f : ℝ → ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    (D.continuityExceptionSet f).Finite := by
  rw [RealSubdivision.continuityExceptionSet]
  exact Set.finite_iUnion (D.finite_gapContinuityExceptionSet hf)

theorem RealSubdivision.continuityExceptionSet_subset_Ioo
    (D : RealSubdivision a b) (f : ℝ → ℝ) :
    D.continuityExceptionSet f ⊆ Set.Ioo a b := by
  intro x hx
  rw [RealSubdivision.continuityExceptionSet] at hx
  rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
  classical
  rw [RealSubdivision.gapContinuityExceptionSet] at hxi
  split at hxi
  next hstrict =>
    exact D.gap_subset_Ioo i
      (strictMonotoneContinuityExceptionSet_subset_Ioo hxi)
  next hnot =>
    exact hxi.elim

theorem RealSubdivision.continuousAt_of_mem_gap_of_not_mem_continuityExceptionSet
    (D : RealSubdivision a b) {f : ℝ → ℝ} (i : Fin (D.n + 1)) {x : ℝ}
    (hx : x ∈ D.gap i) (hxgood : x ∉ D.continuityExceptionSet f)
    (hstrict : StrictMonoOn f (D.gap i) ∨ StrictAntiOn f (D.gap i)) :
    ContinuousAt f x := by
  have hxgapgood : x ∉ D.gapContinuityExceptionSet f i := by
    intro hxbad
    exact hxgood (Set.mem_iUnion.2 ⟨i, hxbad⟩)
  classical
  have hxexception :
      x ∉ strictMonotoneContinuityExceptionSet
        f (D.point i.castSucc) (D.point i.succ) := by
    simpa [RealSubdivision.gapContinuityExceptionSet, hstrict] using hxgapgood
  rcases hstrict with hmono | hanti
  · exact continuousAt_of_strictMonoOn_of_not_mem_exception hmono hx hxexception
  · exact continuousAt_of_strictAntiOn_of_not_mem_exception hanti hx hxexception

/-- Around a point outside the global continuity exception set, a symmetric interval can be
chosen inside its old gap and disjoint from every exception. -/
theorem RealSubdivision.exists_small_Ioo_subset_gap_diff_continuityExceptionSet
    {S : OMinStructure} (D : RealSubdivision a b) {f : ℝ → ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (i : Fin (D.n + 1)) {x : ℝ} (hx : x ∈ D.gap i)
    (hxgood : x ∉ D.continuityExceptionSet f) :
    ∃ ε > 0,
      Set.Ioo (x - ε) (x + ε) ⊆ D.gap i \ D.continuityExceptionSet f := by
  have hfinite := D.finite_continuityExceptionSet hf
  have hopen : IsOpen (D.gap i \ D.continuityExceptionSet f) := by
    simpa only [diff_eq] using isOpen_Ioo.inter hfinite.isClosed.isOpen_compl
  have hxmem : x ∈ D.gap i \ D.continuityExceptionSet f := ⟨hx, hxgood⟩
  rcases mem_nhds_iff_exists_Ioo_subset.1 (hopen.mem_nhds hxmem) with
    ⟨u, v, hxuv, huvsub⟩
  let ε : ℝ := min (x - u) (v - x)
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (sub_pos.mpr hxuv.1) (sub_pos.mpr hxuv.2)
  refine ⟨ε, hε, ?_⟩
  intro y hy
  apply huvsub
  constructor
  · have hεle : ε ≤ x - u := by
      dsimp [ε]
      exact min_le_left _ _
    linarith [hy.1]
  · have hεle : ε ≤ v - x := by
      dsimp [ε]
      exact min_le_right _ _
    linarith [hy.2]

/-- Any behavior subdivision yields the current finite-bad-set local monotonicity API after adding
the finite image-frontier exceptions on its strict gaps. -/
theorem monotonicity_finiteBad_of_behaviorSubdivision
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (D : RealSubdivision a b)
    (hbehavior : ∀ i, D.GapOrderBehavior f i) :
    ∃ bad : Finset ℝ,
      ∀ x ∈ Set.Ioo a b, x ∉ (bad : Set ℝ) →
        ∃ ε > 0,
          Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b ∧
          ContinuousOn f (Set.Ioo (x - ε) (x + ε)) ∧
            (StrictMonoOn f (Set.Ioo (x - ε) (x + ε)) ∨
              StrictAntiOn f (Set.Ioo (x - ε) (x + ε)) ∨
              Set.Subsingleton (f '' Set.Ioo (x - ε) (x + ε))) := by
  classical
  let E : Set ℝ := D.continuityExceptionSet f
  have hEfinite : E.Finite := by
    simpa [E] using D.finite_continuityExceptionSet hf
  let bad : Finset ℝ := D.breakpoints ∪ hEfinite.toFinset
  refine ⟨bad, ?_⟩
  intro x hxIoo hxbad
  have hxbreak : x ∉ (D.breakpoints : Set ℝ) := by
    intro hx
    exact hxbad (by simp [bad, hx])
  have hxE : x ∉ E := by
    intro hx
    apply hxbad
    change x ∈ bad
    exact Finset.mem_union_right D.breakpoints (hEfinite.mem_toFinset.2 hx)
  rcases D.exists_mem_gap_of_mem_Ioo_not_mem_breakpoints hxIoo hxbreak with ⟨i, hxi⟩
  rcases D.exists_small_Ioo_subset_gap_diff_continuityExceptionSet
      hf i hxi (by simpa [E] using hxE) with ⟨ε, hε, hεsub⟩
  have hsubgap : Set.Ioo (x - ε) (x + ε) ⊆ D.gap i := fun y hy => (hεsub hy).1
  have hsubambient : Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b :=
    hsubgap.trans (D.gap_subset_Ioo i)
  rcases hbehavior i with hmono | hanti | hconst
  · have hcont : ContinuousOn f (Set.Ioo (x - ε) (x + ε)) := by
      intro y hy
      exact (D.continuousAt_of_mem_gap_of_not_mem_continuityExceptionSet
        i (hsubgap hy) (hεsub hy).2 (Or.inl hmono)).continuousWithinAt
    exact ⟨ε, hε, hsubambient, hcont, Or.inl (hmono.mono hsubgap)⟩
  · have hcont : ContinuousOn f (Set.Ioo (x - ε) (x + ε)) := by
      intro y hy
      exact (D.continuousAt_of_mem_gap_of_not_mem_continuityExceptionSet
        i (hsubgap hy) (hεsub hy).2 (Or.inr hanti)).continuousWithinAt
    exact ⟨ε, hε, hsubambient, hcont, Or.inr (Or.inl (hanti.mono hsubgap))⟩
  · have hcontgap : ContinuousOn f (D.gap i) :=
      continuousOn_of_subsingleton_image (D.gap_nonempty i) hconst
    have hconst' : Set.Subsingleton (f '' Set.Ioo (x - ε) (x + ε)) := by
      intro y hy z hz
      exact hconst (Set.image_mono hsubgap hy) (Set.image_mono hsubgap hz)
    exact ⟨ε, hε, hsubambient, hcontgap.mono hsubgap,
      Or.inr (Or.inr hconst')⟩

/-- Refine a behavior subdivision at its finite strict-monotonicity continuity exceptions.  Each
new gap remains in one old gap, hence keeps its order behavior, and contains no exception. -/
theorem exists_monotonicitySubdivision
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ D : RealSubdivision a b,
      ∀ i, ContinuousOn f (D.gap i) ∧ D.GapOrderBehavior f i := by
  classical
  rcases exists_behaviorSubdivision (S := S) hab hf with ⟨D₁, hbehavior₁⟩
  let E : Set ℝ := D₁.continuityExceptionSet f
  have hEfinite : E.Finite := by
    simpa [E] using D₁.finite_continuityExceptionSet hf
  let F : Finset ℝ :=
    hEfinite.toFinset ∪ D₁.breakpoints.filter fun x => x ∈ Set.Ioo a b
  have hFsubset : (F : Set ℝ) ⊆ Set.Ioo a b := by
    intro x hx
    rcases Finset.mem_union.1 hx with hxE | hxbreak
    · exact D₁.continuityExceptionSet_subset_Ioo f
        (by simpa [E] using hEfinite.mem_toFinset.1 hxE)
    · exact (Finset.mem_filter.1 hxbreak).2
  let D₂ : RealSubdivision a b := subdivisionOfFinset hab F hFsubset
  have hbreakpoints :
      (D₁.breakpoints : Set ℝ) ⊆ (D₂.breakpoints : Set ℝ) := by
    intro x hx
    have hxbounds : a ≤ x ∧ x ≤ b := by
      rcases D₁.mem_breakpoints_iff.1 hx with ⟨k, rfl⟩
      constructor
      · calc
          a = D₁.point 0 := D₁.point_zero.symm
          _ ≤ D₁.point k := D₁.point.monotone (Fin.zero_le k)
      · calc
          D₁.point k ≤ D₁.point (Fin.last (D₁.n + 1)) :=
            D₁.point.monotone (Fin.le_last k)
          _ = b := D₁.point_last
    rw [show D₂.breakpoints = insert a (insert b F) by
      change (subdivisionOfFinset hab F hFsubset).breakpoints = insert a (insert b F)
      exact RealSubdivision.breakpoints_subdivisionOfFinset hab F hFsubset]
    by_cases hxa : x = a
    · subst x
      exact Finset.mem_insert_self _ _
    by_cases hxb : x = b
    · subst x
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_filter.2
        ⟨hx, lt_of_le_of_ne hxbounds.1 (fun h => hxa h.symm),
          lt_of_le_of_ne hxbounds.2 hxb⟩
  refine ⟨D₂, ?_⟩
  intro i
  rcases D₁.exists_gap_superset_of_breakpoints_subset D₂ hbreakpoints i with
    ⟨j, hgap⟩
  have hgapAvoidsE : ∀ {x}, x ∈ D₂.gap i → x ∉ E := by
    intro x hxgap hxE
    have hxF : x ∈ F :=
      Finset.mem_union_left _ (hEfinite.mem_toFinset.2 hxE)
    have hxbreak : x ∈ (D₂.breakpoints : Set ℝ) := by
      change x ∈ D₂.breakpoints
      simp [D₂, RealSubdivision.breakpoints_subdivisionOfFinset, hxF]
    exact D₂.not_mem_breakpoints_of_mem_gap i hxgap hxbreak
  rcases hbehavior₁ j with hmono | hanti | hconst
  · have hcont : ContinuousOn f (D₂.gap i) := by
      intro x hx
      exact (D₁.continuousAt_of_mem_gap_of_not_mem_continuityExceptionSet
        j (hgap hx) (by simpa [E] using hgapAvoidsE hx) (Or.inl hmono)).continuousWithinAt
    exact ⟨hcont, Or.inl (hmono.mono hgap)⟩
  · have hcont : ContinuousOn f (D₂.gap i) := by
      intro x hx
      exact (D₁.continuousAt_of_mem_gap_of_not_mem_continuityExceptionSet
        j (hgap hx) (by simpa [E] using hgapAvoidsE hx) (Or.inr hanti)).continuousWithinAt
    exact ⟨hcont, Or.inr (Or.inl (hanti.mono hgap))⟩
  · have hcont : ContinuousOn f (D₂.gap i) :=
      (continuousOn_of_subsingleton_image (D₁.gap_nonempty j) hconst).mono hgap
    have hconst' : Set.Subsingleton (f '' D₂.gap i) := by
      intro y hy z hz
      exact hconst (Set.image_mono hgap hy) (Set.image_mono hgap hz)
    exact ⟨hcont, Or.inr (Or.inr hconst')⟩

/-- Exact-behavior strengthening of `exists_monotonicitySubdivision`. -/
theorem exists_exactMonotonicitySubdivision
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ D : RealSubdivision a b,
      ∀ i, ContinuousOn f (D.gap i) ∧
        D.GapOrderBehaviorExactlyOne f i := by
  rcases exists_monotonicitySubdivision (S := S) hab hf with ⟨D, hD⟩
  exact ⟨D, fun i => ⟨(hD i).1, (hD i).2.exactlyOne⟩⟩

/-- The proved finite-bad-set local monotonicity theorem, with the same signature as the exported
API and no nonemptiness hypothesis on the ambient interval. -/
theorem monotonicity_finiteBad
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ bad : Finset ℝ,
      ∀ x ∈ Set.Ioo a b, x ∉ (bad : Set ℝ) →
        ∃ ε > 0,
          Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b ∧
          ContinuousOn f (Set.Ioo (x - ε) (x + ε)) ∧
            (StrictMonoOn f (Set.Ioo (x - ε) (x + ε)) ∨
              StrictAntiOn f (Set.Ioo (x - ε) (x + ε)) ∨
              Set.Subsingleton (f '' Set.Ioo (x - ε) (x + ε))) := by
  by_cases hab : a < b
  · rcases exists_behaviorSubdivision (S := S) hab hf with ⟨D, hD⟩
    exact monotonicity_finiteBad_of_behaviorSubdivision hf D hD
  · refine ⟨∅, ?_⟩
    intro x hx
    exact (hab (hx.1.trans hx.2)).elim

end LeanOMIN
