import LeanOMIN.Chapter2.Coste22

open Set

namespace LeanOMIN

/-! ### Coste 2.2: continuity on the extracted monotone interval -/

/-- A definable strictly increasing map on an open interval is continuous on a smaller open
interval.  The proof first chooses two values strictly inside an open interval contained in the
image, so it never assumes that the endpoints of that image interval have preimages. -/
theorem exists_continuous_strictMonoOn_Ioo
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hmono : StrictMonoOn f (Set.Ioo a b)) :
    ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ Set.Ioo a b ∧
      ContinuousOn f (Set.Ioo l r) ∧ StrictMonoOn f (Set.Ioo l r) := by
  rcases exists_Ioo_subset_image_of_strictMonoOn_Ioo
      (S := S) hab hf hmono with ⟨c, d, hcd, hJ⟩
  obtain ⟨p, hcp, hpd⟩ := exists_between hcd
  obtain ⟨q, hpq, hqd⟩ := exists_between hpd
  rcases hJ ⟨hcp, hpd⟩ with ⟨l, hl, hfl⟩
  rcases hJ ⟨hcp.trans hpq, hqd⟩ with ⟨r, hr, hfr⟩
  have hlr : l < r := by
    apply (hmono.lt_iff_lt hl hr).mp
    simpa [hfl, hfr] using hpq
  have hsub : Set.Ioo l r ⊆ Set.Ioo a b := by
    intro x hx
    exact ⟨hl.1.trans hx.1, hx.2.trans hr.2⟩
  have himg : f '' Set.Ioo l r = Set.Ioo p q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxdom := hsub hx
      constructor
      · simpa [hfl] using hmono hl hxdom hx.1
      · simpa [hfr] using hmono hxdom hr hx.2
    · intro hy
      have hyJ : y ∈ Set.Ioo c d := ⟨hcp.trans hy.1, hy.2.trans hqd⟩
      rcases hJ hyJ with ⟨x, hxdom, hfx⟩
      refine ⟨x, ?_, hfx⟩
      constructor
      · apply (hmono.lt_iff_lt hl hxdom).mp
        simpa [hfl, hfx] using hy.1
      · apply (hmono.lt_iff_lt hxdom hr).mp
        simpa [hfr, hfx] using hy.2
  have hmono' : StrictMonoOn f (Set.Ioo l r) := hmono.mono hsub
  exact ⟨l, r, hlr, hsub,
    continuousOn_of_strictMonoOn_image_eq_Ioo hmono' himg, hmono'⟩

/-- A definable strictly decreasing map on an open interval is continuous on a smaller open
interval.  As in the increasing case, only interior image values are assigned preimages. -/
theorem exists_continuous_strictAntiOn_Ioo
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hanti : StrictAntiOn f (Set.Ioo a b)) :
    ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ Set.Ioo a b ∧
      ContinuousOn f (Set.Ioo l r) ∧ StrictAntiOn f (Set.Ioo l r) := by
  rcases exists_Ioo_subset_image_of_strictAntiOn_Ioo
      (S := S) hab hf hanti with ⟨c, d, hcd, hJ⟩
  obtain ⟨p, hcp, hpd⟩ := exists_between hcd
  obtain ⟨q, hpq, hqd⟩ := exists_between hpd
  rcases hJ ⟨hcp, hpd⟩ with ⟨r, hr, hfr⟩
  rcases hJ ⟨hcp.trans hpq, hqd⟩ with ⟨l, hl, hfl⟩
  have hlr : l < r := by
    apply (hanti.dual_right.lt_iff_lt hl hr).mp
    change f r < f l
    simpa [hfl, hfr] using hpq
  have hsub : Set.Ioo l r ⊆ Set.Ioo a b := by
    intro x hx
    exact ⟨hl.1.trans hx.1, hx.2.trans hr.2⟩
  have himg : f '' Set.Ioo l r = Set.Ioo p q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxdom := hsub hx
      constructor
      · simpa [hfr] using hanti hxdom hr hx.2
      · simpa [hfl] using hanti hl hxdom hx.1
    · intro hy
      have hyJ : y ∈ Set.Ioo c d := ⟨hcp.trans hy.1, hy.2.trans hqd⟩
      rcases hJ hyJ with ⟨x, hxdom, hfx⟩
      refine ⟨x, ?_, hfx⟩
      constructor
      · apply (hanti.dual_right.lt_iff_lt hl hxdom).mp
        change f x < f l
        simpa [hfl, hfx] using hy.2
      · apply (hanti.dual_right.lt_iff_lt hxdom hr).mp
        change f r < f x
        simpa [hfr, hfx] using hy.1
  have hanti' : StrictAntiOn f (Set.Ioo l r) := hanti.mono hsub
  exact ⟨l, r, hlr, hsub,
    continuousOn_of_strictAntiOn_image_eq_Ioo hanti' himg, hanti'⟩

/-- A map whose image on a nonempty set is a singleton is continuous there. -/
theorem continuousOn_of_subsingleton_image {f : ℝ → ℝ} {s : Set ℝ}
    (hs : s.Nonempty) (hf : Set.Subsingleton (f '' s)) :
    ContinuousOn f s := by
  rcases hs with ⟨x, hx⟩
  exact continuousOn_const.congr fun y hy =>
    hf ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩

/-- Coste, Lemma 2.2.  Every definable scalar map on a nontrivial open interval has a smaller
open interval on which it is continuous and is either strictly increasing, strictly decreasing,
or constant. -/
theorem coste22_exists_continuous_const_or_strictMonotoneOn_Ioo
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      ContinuousOn f (Set.Ioo u v) ∧
        (StrictMonoOn f (Set.Ioo u v) ∨
          StrictAntiOn f (Set.Ioo u v) ∨
          Set.Subsingleton (f '' Set.Ioo u v)) := by
  by_cases hconst :
      ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
        Set.Subsingleton (f '' Set.Ioo u v)
  · rcases hconst with ⟨u, v, huv, hsub, hconst⟩
    exact ⟨u, v, huv, hsub,
      continuousOn_of_subsingleton_image (Set.nonempty_Ioo.2 huv) hconst,
      Or.inr (Or.inr hconst)⟩
  · have hNoConst :
        ∀ u v : ℝ, Set.Ioo u v ⊆ Set.Ioo a b → u < v →
          ¬ Set.Subsingleton (f '' Set.Ioo u v) := by
      intro u v hsub huv hsingleton
      exact hconst ⟨u, v, huv, hsub, hsingleton⟩
    rcases coste22_exists_strictMonotoneOn_Ioo
        (S := S) hab hf hNoConst with ⟨c, d, hcd, hcdSub, hmono | hanti⟩
    · have hfcd : DefinableMapOf S.Definable (Set.Ioo c d) f :=
        definableMapOf_restrict_Ioo_subset
          (S := S) (f := f) (a := a) (b := b) (u := c) (v := d) hcdSub hf
      rcases exists_continuous_strictMonoOn_Ioo
          (S := S) hcd hfcd hmono with ⟨u, v, huv, huvSub, hcont, hmono'⟩
      exact ⟨u, v, huv, huvSub.trans hcdSub, hcont, Or.inl hmono'⟩
    · have hfcd : DefinableMapOf S.Definable (Set.Ioo c d) f :=
        definableMapOf_restrict_Ioo_subset
          (S := S) (f := f) (a := a) (b := b) (u := c) (v := d) hcdSub hf
      rcases exists_continuous_strictAntiOn_Ioo
          (S := S) hcd hfcd hanti with ⟨u, v, huv, huvSub, hcont, hanti'⟩
      exact ⟨u, v, huv, huvSub.trans hcdSub, hcont, Or.inr (Or.inl hanti')⟩

end LeanOMIN
