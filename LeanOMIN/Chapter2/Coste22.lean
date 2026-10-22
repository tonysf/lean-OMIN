import LeanOMIN.Chapter2.CrossPatterns

open Set

namespace LeanOMIN

/-! ### Coste 2.2: eliminating the two turning patterns -/

/-- The witness-based interior used earlier is the ordinary topological interior. -/
theorem dropRightInteriorSet_eq_interior_dropRightSet
    (f : ℝ → ℝ) (a b x : ℝ) :
    dropRightInteriorSet f a b x = interior (dropRightSet f a b x) := by
  ext z
  constructor
  · rintro ⟨u, v, -, hz, hsub⟩
    exact mem_interior_iff_mem_nhds.2 <|
      mem_nhds_iff_exists_Ioo_subset.2 ⟨u, v, hz, hsub⟩
  · intro hz
    rcases mem_nhds_iff_exists_Ioo_subset.1
        (mem_interior_iff_mem_nhds.1 hz) with ⟨u, v, hzuv, hsub⟩
    exact ⟨u, v, lt_trans hzuv.1 hzuv.2, hzuv, hsub⟩

/-- A crossing pattern occurs at a point of its ambient interval. -/
theorem mem_Ioo_of_crossPattern
    {f : ℝ → ℝ} {a b x : ℝ} {l r : LocalSign}
    (hpat : CrossPattern f a b l r x) :
    x ∈ Set.Ioo a b := by
  rcases hpat with ⟨ε, hεpos, hsub, -⟩
  exact hsub ⟨by linarith, by linarith⟩

/-- A crossing pattern remains valid when its ambient interval is enlarged. -/
theorem crossPattern_mono_ambient
    {f : ℝ → ℝ} {a b c d x : ℝ} {l r : LocalSign}
    (hsub : Set.Ioo a b ⊆ Set.Ioo c d)
    (hpat : CrossPattern f a b l r x) :
    CrossPattern f c d l r x := by
  rcases hpat with ⟨ε, hεpos, hεsub, hcross⟩
  exact ⟨ε, hεpos, hεsub.trans hsub, hcross⟩

/-- A crossing pattern can be restricted to any smaller open interval containing its center. -/
theorem crossPattern_restrict_Ioo
    {f : ℝ → ℝ} {a b u v x : ℝ} {l r : LocalSign}
    (hpat : CrossPattern f a b l r x) (hx : x ∈ Set.Ioo u v) :
    CrossPattern f u v l r x := by
  rcases hpat with ⟨ε, hεpos, -, hcross⟩
  let δ : ℝ := min ε (min (x - u) (v - x))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min hεpos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hδleε : δ ≤ ε := by
    dsimp [δ]
    exact min_le_left _ _
  have hδleft : δ ≤ x - u := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδright : δ ≤ v - x := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδpos, ?_, ?_⟩
  · intro y hy
    constructor <;> linarith [hy.1, hy.2]
  · intro t y ht1 ht2 hy1 hy2
    exact hcross t y (by linarith) ht2 hy1 (by linarith)

@[simp] theorem neg_mem_reflected_Ioo_iff {a b x : ℝ} :
    -x ∈ Set.Ioo (-b) (-a) ↔ x ∈ Set.Ioo a b := by
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

/-- Membership in a reflected interval, written in the direction used by domain reflection. -/
theorem neg_mem_Ioo_of_mem_reflected_Ioo {a b x : ℝ}
    (hx : x ∈ Set.Ioo (-b) (-a)) :
    -x ∈ Set.Ioo a b := by
  constructor <;> linarith [hx.1, hx.2]

@[simp] theorem neg_mem_Ioo_iff_mem_reflected_Ioo {a b x : ℝ} :
    -x ∈ Set.Ioo a b ↔ x ∈ Set.Ioo (-b) (-a) := by
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

/-- Reflection reverses inclusions of open real intervals. -/
theorem reflected_Ioo_subset_reflected_Ioo
    {a b c d : ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioo c d) :
    Set.Ioo (-b) (-a) ⊆ Set.Ioo (-d) (-c) := by
  intro x hx
  have hneg : -x ∈ Set.Ioo a b := (neg_mem_reflected_Ioo_iff (a := a) (b := b) (x := -x)).1 <| by
    simpa using hx
  have := hsub hneg
  constructor <;> linarith [this.1, this.2]

/-- Precomposing by `x ↦ -x` preserves definability on the reflected interval. -/
theorem definableMapOf_reflect_domain
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableMapOf S.Definable (Set.Ioo (-b) (-a)) (fun t => f (-t)) := by
  have hnegUniv :
      DefinableMapOf S.Definable (Set.univ : Set ℝ) (fun t : ℝ => -t) := by
    simpa using S.definableRealAffine (-1) 0
  have hneg :
      DefinableMapOf S.Definable (Set.Ioo (-b) (-a)) (fun t : ℝ => -t) :=
    S.definable_restrict (by intro t ht; simp)
      (S.definable_Ioo (-b) (-a)) hnegUniv
  have hmaps : MapsTo (fun t : ℝ => -t) (Set.Ioo (-b) (-a)) (Set.Ioo a b) :=
    fun _ ht => neg_mem_Ioo_of_mem_reflected_Ioo ht
  simpa [Function.comp_def] using S.definable_comp hneg hf hmaps

/-- Postcomposing a definable scalar map by negation preserves definability. -/
theorem definableMapOf_neg_output
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f) :
    DefinableMapOf S.Definable (Set.Ioo a b) (fun t => -f t) := by
  have hneg :
      DefinableMapOf S.Definable (Set.univ : Set ℝ) (fun t : ℝ => -t) := by
    simpa using S.definableRealAffine (-1) 0
  have hmaps : MapsTo f (Set.Ioo a b) (Set.univ : Set ℝ) := by
    intro _ _
    exact Set.mem_univ _
  simpa [Function.comp_def] using S.definable_comp hf hneg hmaps

/-- Domain reflection preserves the `Φ+,+` pattern. -/
theorem locPattern_pp_reflect_domain
    {f : ℝ → ℝ} {a b x : ℝ}
    (hpat : locPattern_pp f a b x) :
    locPattern_pp (fun t => f (-t)) (-b) (-a) (-x) := by
  rcases hpat with ⟨ε, hεpos, hsub, hleft, hright⟩
  refine ⟨ε, hεpos, ?_, ?_, ?_⟩
  · intro y hy
    have hneg : -y ∈ Set.Ioo a b := hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩
    constructor <;> linarith [hneg.1, hneg.2]
  · intro y hy1 hy2
    have hxy : x < -y := by linarith
    have hyε : -y < x + ε := by linarith
    simpa using hright (-y) hxy hyε
  · intro y hy1 hy2
    have hyx : -y < x := by linarith
    have hεy : x - ε < -y := by linarith
    simpa using hleft (-y) hεy hyx

/-- A `Ψ+,−` pattern for the reflected function is a `Ψ−,+` pattern for the original one. -/
theorem crossPattern_pm_reflect_domain
    {f : ℝ → ℝ} {a b x : ℝ}
    (hpat : crossPattern_pm (fun t => f (-t)) a b x) :
    crossPattern_mp f (-b) (-a) (-x) := by
  rcases hpat with ⟨ε, hεpos, hsub, hcross⟩
  refine ⟨ε, hεpos, ?_, ?_⟩
  · intro y hy
    have hneg : -y ∈ Set.Ioo a b := hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩
    constructor <;> linarith [hneg.1, hneg.2]
  · intro t u ht1 ht2 hu1 hu2
    have hleft1 : x - ε < -u := by linarith
    have hleft2 : -u < x := by linarith
    have hright1 : x < -t := by linarith
    have hright2 : -t < x + ε := by linarith
    simpa using hcross (-u) (-t) hleft1 hleft2 hright1 hright2

/-- Injectivity is preserved by domain reflection. -/
theorem injOn_reflect_domain
    {f : ℝ → ℝ} {a b : ℝ}
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    Set.InjOn (fun t => f (-t)) (Set.Ioo (-b) (-a)) := by
  intro x hx y hy hxy
  have hx' : -x ∈ Set.Ioo a b := neg_mem_Ioo_of_mem_reflected_Ioo hx
  have hy' : -y ∈ Set.Ioo a b := neg_mem_Ioo_of_mem_reflected_Ioo hy
  have hneg : -x = -y := hinj hx' hy' hxy
  linarith

/-- The interval extracted from an infinite `Φ+,+` locus may retain ambient injectivity. -/
theorem exists_Ioo_subset_locPatternPP_and_injOn_of_infinite
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b))
    (hInf : {x : ℝ | locPattern_pp f a b x}.Infinite) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      Set.InjOn f (Set.Ioo u v) ∧
      ∀ x ∈ Set.Ioo u v, locPattern_pp f u v x := by
  rcases exists_Ioo_subset_locPatternPP_of_infinite
      (S := S) (f := f) (a := a) (b := b) hf hInf with ⟨u, v, huv, hpat⟩
  have hsub : Set.Ioo u v ⊆ Set.Ioo a b := by
    intro x hx
    exact mem_Ioo_of_locPattern (hpat x hx)
  refine ⟨u, v, huv, hsub, hinj.mono hsub, ?_⟩
  intro x hx
  exact locPattern_restrict_Ioo (hpat x hx) hx

/-- Coste's boundary construction.  If `Cₓ = {y>x | f y<f x}` has nonempty interior, then the
infimum of that interior lies to the right of `x` and satisfies `Ψ+,−`.

The finite-frontier argument is what upgrades membership/nonmembership in `Cₓ` to whole one-sided
intervals around the boundary point. -/
theorem exists_crossPattern_pm_at_sInf_dropRightInterior
    {S : OMinStructure} {f : ℝ → ℝ} {a b x : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a b)
    (hpat : locPattern_pp f a b x)
    (hInt : (dropRightInteriorSet f a b x).Nonempty) :
    ∃ z ∈ Set.Ioo a b, x < z ∧ crossPattern_pm f a b z := by
  let C : Set ℝ := dropRightSet f a b x
  let A : Set ℝ := interior C
  let z : ℝ := sInf A
  have hAne : A.Nonempty := by
    simpa [A, C, dropRightInteriorSet_eq_interior_dropRightSet] using hInt
  have hAbdd : BddBelow A := by
    refine ⟨x, ?_⟩
    intro y hy
    exact (interior_subset hy).2.1.le
  have hxz : x < z := by
    rcases hpat with ⟨ε, hεpos, -, -, hright⟩
    let r : ℝ := x + ε / 2
    have hxr : x < r := by
      dsimp [r]
      linarith
    have hrLower : ∀ y ∈ A, r ≤ y := by
      intro y hy
      have hyC : y ∈ C := interior_subset hy
      by_contra hry
      have hyr : y < r := lt_of_not_ge hry
      have hyε : y < x + ε := by
        dsimp [r] at hyr
        linarith
      have hxy : x < y := hyC.2.1
      have hgt : f x < f y := hright y hxy hyε
      exact (not_lt_of_gt hgt) hyC.2.2
    have hrz : r ≤ z := le_csInf hAne hrLower
    exact lt_of_lt_of_le hxr hrz
  have hzIoo : z ∈ Set.Ioo a b := by
    rcases hAne with ⟨y, hy⟩
    have hyC : y ∈ C := interior_subset hy
    have hzy : z ≤ y := csInf_le hAbdd hy
    exact ⟨lt_trans hx.1 hxz, lt_of_le_of_lt hzy hyC.1.2⟩
  have hzNotA : z ∉ A := by
    intro hzA
    have hnhds : A ∈ nhds z := isOpen_interior.mem_nhds hzA
    rcases mem_nhds_iff_exists_Ioo_subset.1 hnhds with ⟨p, q, hzpq, hpq⟩
    let y : ℝ := (p + z) / 2
    have hypq : y ∈ Set.Ioo p q := by
      dsimp [y]
      constructor <;> linarith [hzpq.1, hzpq.2]
    have hyA : y ∈ A := hpq hypq
    have hzy : z ≤ y := csInf_le hAbdd hyA
    dsimp [y] at hzy
    linarith [hzpq.1]
  have hCdef : DefinableSetOf S.Definable C := by
    simpa [C] using
      (definable_dropRightSet (S := S) (f := f) (a := a) (b := b) (x := x) hf)
  have hFrontier : (frontier C).Finite := S.finiteFrontierReal hCdef
  rcases exists_Ioo_disjoint_sdiff_singleton_of_finite hFrontier z with
    ⟨p, q, hzpq, havoid⟩
  have hdisjLeft : Disjoint (Set.Ioo p z) (frontier C) := by
    rw [Set.disjoint_left]
    intro y hy hyFrontier
    have hyneq : y ≠ z := ne_of_lt hy.2
    exact (Set.disjoint_left.1 havoid)
      ⟨hy.1, lt_trans hy.2 hzpq.2⟩ ⟨hyFrontier, by simp [hyneq]⟩
  have hdisjRight : Disjoint (Set.Ioo z q) (frontier C) := by
    rw [Set.disjoint_left]
    intro y hy hyFrontier
    have hyneq : y ≠ z := ne_of_gt hy.1
    exact (Set.disjoint_left.1 havoid)
      ⟨lt_trans hzpq.1 hy.1, hy.2⟩ ⟨hyFrontier, by simp [hyneq]⟩
  have hleftCompl : Set.Ioo p z ⊆ Cᶜ := by
    rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hdisjLeft with hleft | hleft
    · exfalso
      let y : ℝ := (p + z) / 2
      have hy : y ∈ Set.Ioo p z := by
        dsimp [y]
        constructor <;> linarith [hzpq.1]
      have hyA : y ∈ A := by
        exact mem_interior.2 ⟨Set.Ioo p z, hleft, isOpen_Ioo, hy⟩
      have hzy : z ≤ y := csInf_le hAbdd hyA
      dsimp [y] at hzy
      linarith [hzpq.1]
    · exact hleft
  have hrightC : Set.Ioo z q ⊆ C := by
    rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hdisjRight with hright | hright
    · exact hright
    · exfalso
      rcases exists_lt_of_csInf_lt hAne hzpq.2 with ⟨y, hyA, hyq⟩
      have hzy : z ≤ y := csInf_le hAbdd hyA
      have hzy' : z < y := lt_of_le_of_ne hzy <| by
        intro hEq
        apply hzNotA
        simpa [hEq] using hyA
      exact hright ⟨hzy', hyq⟩ (interior_subset hyA)
  let l : ℝ := max p x
  let r : ℝ := min q b
  let ε : ℝ := min (z - l) (r - z)
  have hlz : l < z := by
    dsimp [l]
    exact max_lt hzpq.1 hxz
  have hzr : z < r := by
    dsimp [r]
    exact lt_min hzpq.2 hzIoo.2
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact lt_min (sub_pos.mpr hlz) (sub_pos.mpr hzr)
  have hεleft : ε ≤ z - l := by
    dsimp [ε]
    exact min_le_left _ _
  have hεright : ε ≤ r - z := by
    dsimp [ε]
    exact min_le_right _ _
  have hεsub : Set.Ioo (z - ε) (z + ε) ⊆ Set.Ioo a b := by
    intro y hy
    have hxl : x ≤ l := by
      dsimp [l]
      exact le_max_right _ _
    have hrb : r ≤ b := by
      dsimp [r]
      exact min_le_right _ _
    constructor <;> linarith [hy.1, hy.2, hx.1]
  have hleftBarrier : ∀ t, z - ε < t → t < z → f t > f x := by
    intro t ht1 ht2
    have hpl : p ≤ l := by
      dsimp [l]
      exact le_max_left _ _
    have hxl : x ≤ l := by
      dsimp [l]
      exact le_max_right _ _
    have htLeft : t ∈ Set.Ioo p z := ⟨by linarith, ht2⟩
    have htNotC : t ∉ C := hleftCompl htLeft
    have htIoo : t ∈ Set.Ioo a b := hεsub ⟨ht1, by linarith [hεpos]⟩
    have hxt : x < t := by linarith
    have hnotlt : ¬ f t < f x := by
      intro hlt
      exact htNotC ⟨htIoo, hxt, hlt⟩
    have hne : f t ≠ f x := by
      intro hEq
      have htx : t = x := hinj htIoo hx hEq
      linarith
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
  have hrightBarrier : ∀ u, z < u → u < z + ε → f u < f x := by
    intro u hu1 hu2
    have hrq : r ≤ q := by
      dsimp [r]
      exact min_le_left _ _
    have huRight : u ∈ Set.Ioo z q := ⟨hu1, by linarith⟩
    exact (hrightC huRight).2.2
  refine ⟨z, hzIoo, hxz, ?_⟩
  exact crossPattern_pm_of_value_barrier hεpos hεsub hleftBarrier hrightBarrier

/-- Coste's maximum argument: a right-cofinal family of `Ψ+,−` witnesses is infinite. -/
theorem crossPatternPMSet_infinite_of_right_cofinal
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcofinal : ∀ x ∈ Set.Ioo a b,
      ∃ z ∈ Set.Ioo a b, x < z ∧ crossPattern_pm f a b z) :
    {z : ℝ | crossPattern_pm f a b z}.Infinite := by
  have hne : {z : ℝ | crossPattern_pm f a b z}.Nonempty := by
    obtain ⟨x, hx⟩ := exists_between hab
    rcases hcofinal x hx with ⟨z, -, -, hz⟩
    exact ⟨z, hz⟩
  intro hfin
  rcases Set.Finite.subset_interval_has_max hfin hne with ⟨m, hm, hmmax⟩
  have hmPat : crossPattern_pm f a b m := hm
  have hmIoo : m ∈ Set.Ioo a b := mem_Ioo_of_crossPattern hmPat
  rcases hcofinal m hmIoo with ⟨z, -, hmz, hz⟩
  exact (not_lt_of_ge (hmmax z hz)) hmz

/-- On an injective `Φ+,+` interval, Coste's boundary construction produces a smaller interval
on which `Ψ+,−` holds everywhere. -/
theorem exists_Ioo_subset_crossPatternPM_of_locPatternPP_and_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b))
    (hpat : ∀ x ∈ Set.Ioo a b, locPattern_pp f a b x) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      ∀ z ∈ Set.Ioo u v, crossPattern_pm f u v z := by
  rcases exists_tail_rightDropInterior_nonempty_of_locPattern_pp_on_Ioo_and_injOn
      (S := S) (f := f) (a := a) (b := b) hab hf hinj hpat with
    ⟨c, hac, hcb, hdrop⟩
  have hsub : Set.Ioo c b ⊆ Set.Ioo a b := by
    intro x hx
    exact ⟨lt_of_le_of_lt hac hx.1, hx.2⟩
  have hfcb : DefinableMapOf S.Definable (Set.Ioo c b) f :=
    definableMapOf_restrict_Ioo_subset
      (S := S) (f := f) (a := a) (b := b) (u := c) (v := b) hsub hf
  have hinjcb : Set.InjOn f (Set.Ioo c b) := hinj.mono hsub
  have hpatcb : ∀ x ∈ Set.Ioo c b, locPattern_pp f c b x := by
    intro x hx
    exact locPattern_restrict_Ioo (hpat x (hsub hx)) hx
  have hcofinal : ∀ x ∈ Set.Ioo c b,
      ∃ z ∈ Set.Ioo c b, x < z ∧ crossPattern_pm f c b z := by
    intro x hx
    exact exists_crossPattern_pm_at_sInf_dropRightInterior
      (S := S) (f := f) (a := c) (b := b) (x := x)
      hfcb hinjcb hx (hpatcb x hx) (hdrop x hx)
  have hInf : {z : ℝ | crossPattern_pm f c b z}.Infinite :=
    crossPatternPMSet_infinite_of_right_cofinal hcb hcofinal
  have hDef : DefinableSetOf S.Definable {z : ℝ | crossPattern_pm f c b z} :=
    definable_crossPatternPMSet (S := S) (f := f) (a := c) (b := b) hfcb
  rcases definable_infinite_subset_real_contains_Ioo (S := S) hDef hInf with
    ⟨u, v, huv, huvPat⟩
  have huvSub : Set.Ioo u v ⊆ Set.Ioo c b := by
    intro z hz
    have hzPat : crossPattern_pm f c b z := huvPat hz
    exact mem_Ioo_of_crossPattern hzPat
  refine ⟨u, v, huv, huvSub.trans hsub, ?_⟩
  intro z hz
  have hzPat : crossPattern_pm f c b z := huvPat hz
  exact crossPattern_restrict_Ioo hzPat hz

/-- The `Φ+,+` locus of a definable injective interval map is finite. -/
theorem finite_locPatternPPSet_of_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    {x : ℝ | locPattern_pp f a b x}.Finite := by
  by_contra hInf
  rcases exists_Ioo_subset_locPatternPP_and_injOn_of_infinite
      (S := S) (f := f) (a := a) (b := b) hf hinj hInf with
    ⟨u, v, huv, huvSub, hinjuv, hpatuv⟩
  have hfuv : DefinableMapOf S.Definable (Set.Ioo u v) f :=
    definableMapOf_restrict_Ioo_subset
      (S := S) (f := f) (a := a) (b := b) (u := u) (v := v) huvSub hf
  rcases exists_Ioo_subset_crossPatternPM_of_locPatternPP_and_injOn
      (S := S) (f := f) (a := u) (b := v) huv hfuv hinjuv hpatuv with
    ⟨c, d, hcd, hcdSub, hpm⟩
  let g : ℝ → ℝ := fun t => f (-t)
  have hg : DefinableMapOf S.Definable (Set.Ioo (-d) (-c)) g := by
    simpa [g] using
      (definableMapOf_reflect_domain (S := S) (f := f) (a := c) (b := d)
        (definableMapOf_restrict_Ioo_subset
          (S := S) (f := f) (a := u) (b := v) (u := c) (v := d) hcdSub hfuv))
  have hinjcd : Set.InjOn f (Set.Ioo c d) := hinjuv.mono hcdSub
  have hinjg : Set.InjOn g (Set.Ioo (-d) (-c)) := by
    simpa [g] using injOn_reflect_domain (f := f) (a := c) (b := d) hinjcd
  have hpatg : ∀ t ∈ Set.Ioo (-d) (-c), locPattern_pp g (-d) (-c) t := by
    intro t ht
    have hneg : -t ∈ Set.Ioo c d := neg_mem_Ioo_of_mem_reflected_Ioo ht
    have hfpat : locPattern_pp f c d (-t) := by
      exact locPattern_restrict_Ioo (hpatuv (-t) (hcdSub hneg)) hneg
    simpa [g] using locPattern_pp_reflect_domain hfpat
  rcases exists_Ioo_subset_crossPatternPM_of_locPatternPP_and_injOn
      (S := S) (f := g) (a := -d) (b := -c) (by linarith) hg hinjg hpatg with
    ⟨p, q, hpq, hpqSub, hpmg⟩
  let t : ℝ := (p + q) / 2
  have ht : t ∈ Set.Ioo p q := by
    dsimp [t]
    constructor <;> linarith
  have htReflected : t ∈ Set.Ioo (-d) (-c) := hpqSub ht
  have hneg : -t ∈ Set.Ioo c d := neg_mem_Ioo_of_mem_reflected_Ioo htReflected
  have hpmAt : crossPattern_pm f c d (-t) := hpm (-t) hneg
  have hmpNarrow : crossPattern_mp f (-q) (-p) (-t) := by
    simpa [g] using crossPattern_pm_reflect_domain (hpmg t ht)
  have hreflectSub : Set.Ioo (-q) (-p) ⊆ Set.Ioo c d :=
    by simpa using reflected_Ioo_subset_reflected_Ioo hpqSub
  have hmpAt : crossPattern_mp f c d (-t) :=
    crossPattern_mono_ambient hreflectSub hmpNarrow
  exact not_crossPattern_pm_and_mp_at_point hpmAt hmpAt

/-- Negating the output transfers finiteness of `Φ+,+` to `Φ−,−`. -/
theorem finite_locPatternMMSet_of_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    {x : ℝ | locPattern_mm f a b x}.Finite := by
  have hfneg : DefinableMapOf S.Definable (Set.Ioo a b) (fun t => -f t) :=
    definableMapOf_neg_output (S := S) hf
  have hinjneg : Set.InjOn (fun t => -f t) (Set.Ioo a b) := by
    intro x hx y hy hxy
    apply hinj hx hy
    linarith
  have hfin := finite_locPatternPPSet_of_injOn
    (S := S) (f := fun t => -f t) (a := a) (b := b) hfneg hinjneg
  simpa only [locPattern_pp_neg_iff_locPattern_mm] using hfin

/-- At every point of an injective definable interval map, exactly one of the four local sign
combinations is available (only existence is needed here). -/
theorem locPattern_four_cases_of_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b x : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a b) :
    locPattern_pp f a b x ∨ locPattern_pm f a b x ∨
      locPattern_mp f a b x ∨ locPattern_mm f a b x := by
  let A : Set ℝ := {y : ℝ | y ∈ Set.Ioo a b ∧ f x < f y}
  have hAdef : DefinableSetOf S.Definable A := by
    simpa [A] using
      (definable_gtLevelSet_of_definableMap
        (S := S) (f := f) (a := a) (b := b) (y := f x) hf)
  have hFrontier : (frontier A).Finite := S.finiteFrontierReal hAdef
  rcases exists_Ioo_disjoint_sdiff_singleton_of_finite hFrontier x with
    ⟨p, q, hxpq, havoid⟩
  let l : ℝ := max p a
  let r : ℝ := min q b
  have hlx : l < x := by
    dsimp [l]
    exact max_lt hxpq.1 hx.1
  have hxr : x < r := by
    dsimp [r]
    exact lt_min hxpq.2 hx.2
  have hdisjLeft : Disjoint (Set.Ioo l x) (frontier A) := by
    rw [Set.disjoint_left]
    intro y hy hyFrontier
    have hpl : p ≤ l := by
      dsimp [l]
      exact le_max_left _ _
    have hyneq : y ≠ x := ne_of_lt hy.2
    exact (Set.disjoint_left.1 havoid)
      ⟨lt_of_le_of_lt hpl hy.1, lt_trans hy.2 hxpq.2⟩
      ⟨hyFrontier, by simp [hyneq]⟩
  have hdisjRight : Disjoint (Set.Ioo x r) (frontier A) := by
    rw [Set.disjoint_left]
    intro y hy hyFrontier
    have hrq : r ≤ q := by
      dsimp [r]
      exact min_le_left _ _
    have hyneq : y ≠ x := ne_of_gt hy.1
    exact (Set.disjoint_left.1 havoid)
      ⟨lt_trans hxpq.1 hy.1, lt_of_lt_of_le hy.2 hrq⟩
      ⟨hyFrontier, by simp [hyneq]⟩
  rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hdisjLeft with
    hleftAbove | hleftNotAbove
  <;> rcases Ioo_subset_or_subset_compl_of_disjoint_frontier hdisjRight with
    hrightAbove | hrightNotAbove
  all_goals
    let ε : ℝ := min (x - l) (r - x)
    have hεpos : 0 < ε := by
      dsimp [ε]
      exact lt_min (sub_pos.mpr hlx) (sub_pos.mpr hxr)
    have hεleft : ε ≤ x - l := by
      dsimp [ε]
      exact min_le_left _ _
    have hεright : ε ≤ r - x := by
      dsimp [ε]
      exact min_le_right _ _
    have hεsub : Set.Ioo (x - ε) (x + ε) ⊆ Set.Ioo a b := by
      intro y hy
      have hal : a ≤ l := by
        dsimp [l]
        exact le_max_right _ _
      have hrb : r ≤ b := by
        dsimp [r]
        exact min_le_right _ _
      constructor <;> linarith [hy.1, hy.2]
  · left
    refine ⟨ε, hεpos, hεsub, ?_, ?_⟩
    · intro y hy1 hy2
      exact (hleftAbove ⟨by linarith, hy2⟩).2
    · intro y hy1 hy2
      exact (hrightAbove ⟨hy1, by linarith⟩).2
  · right; left
    refine ⟨ε, hεpos, hεsub, ?_, ?_⟩
    · intro y hy1 hy2
      exact (hleftAbove ⟨by linarith, hy2⟩).2
    · intro y hy1 hy2
      have hyIoo : y ∈ Set.Ioo a b := hεsub ⟨by linarith [hεpos], hy2⟩
      have hyNotA : y ∉ A := hrightNotAbove ⟨hy1, by linarith⟩
      have hnot : ¬f x < f y := fun hlt => hyNotA ⟨hyIoo, hlt⟩
      have hne : f y ≠ f x := by
        intro hEq
        have hyx : y = x := hinj hyIoo hx hEq
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne
  · right; right; left
    refine ⟨ε, hεpos, hεsub, ?_, ?_⟩
    · intro y hy1 hy2
      have hyIoo : y ∈ Set.Ioo a b := hεsub ⟨hy1, by linarith [hεpos]⟩
      have hyNotA : y ∉ A := hleftNotAbove ⟨by linarith, hy2⟩
      have hnot : ¬f x < f y := fun hlt => hyNotA ⟨hyIoo, hlt⟩
      have hne : f y ≠ f x := by
        intro hEq
        have hyx : y = x := hinj hyIoo hx hEq
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne
    · intro y hy1 hy2
      exact (hrightAbove ⟨hy1, by linarith⟩).2
  · right; right; right
    refine ⟨ε, hεpos, hεsub, ?_, ?_⟩
    · intro y hy1 hy2
      have hyIoo : y ∈ Set.Ioo a b := hεsub ⟨hy1, by linarith [hεpos]⟩
      have hyNotA : y ∉ A := hleftNotAbove ⟨by linarith, hy2⟩
      have hnot : ¬f x < f y := fun hlt => hyNotA ⟨hyIoo, hlt⟩
      have hne : f y ≠ f x := by
        intro hEq
        have hyx : y = x := hinj hyIoo hx hEq
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne
    · intro y hy1 hy2
      have hyIoo : y ∈ Set.Ioo a b := hεsub ⟨by linarith [hεpos], hy2⟩
      have hyNotA : y ∉ A := hrightNotAbove ⟨hy1, by linarith⟩
      have hnot : ¬f x < f y := fun hlt => hyNotA ⟨hyIoo, hlt⟩
      have hne : f y ≠ f x := by
        intro hEq
        have hyx : y = x := hinj hyIoo hx hEq
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) hne

/-- Once the two turning-pattern loci are finite, the four-pattern cover yields a strictly
monotone smaller interval. -/
theorem exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      (StrictMonoOn f (Set.Ioo u v) ∨ StrictAntiOn f (Set.Ioo u v)) := by
  let PP : Set ℝ := {x : ℝ | locPattern_pp f a b x}
  let PM : Set ℝ := {x : ℝ | locPattern_pm f a b x}
  let MP : Set ℝ := {x : ℝ | locPattern_mp f a b x}
  let MM : Set ℝ := {x : ℝ | locPattern_mm f a b x}
  have hPP : PP.Finite := by
    simpa [PP] using finite_locPatternPPSet_of_injOn
      (S := S) (f := f) (a := a) (b := b) hf hinj
  have hMM : MM.Finite := by
    simpa [MM] using finite_locPatternMMSet_of_injOn
      (S := S) (f := f) (a := a) (b := b) hf hinj
  have hcover : Set.Ioo a b ⊆ ((PP ∪ PM) ∪ MP) ∪ MM := by
    intro x hx
    rcases locPattern_four_cases_of_injOn
        (S := S) (f := f) (a := a) (b := b) hf hinj hx with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  by_cases hPMInf : PM.Infinite
  · rcases exists_Ioo_subset_locPatternPM_of_infinite
        (S := S) (f := f) (a := a) (b := b) hf (by simpa [PM] using hPMInf) with
      ⟨u, v, huv, hpat⟩
    have hsub : Set.Ioo u v ⊆ Set.Ioo a b := by
      intro x hx
      exact mem_Ioo_of_locPattern (hpat x hx)
    refine ⟨u, v, huv, hsub, Or.inr ?_⟩
    exact strictAntiOn_of_locPattern_pm
      (fun x hx => locPattern_restrict_Ioo (hpat x hx) hx)
  · have hPM : PM.Finite := Set.not_infinite.mp hPMInf
    have hMPInf : MP.Infinite := by
      by_contra hMPInf
      have hMP : MP.Finite := Set.not_infinite.mp hMPInf
      have hAll : (((PP ∪ PM) ∪ MP) ∪ MM).Finite :=
        ((hPP.union hPM).union hMP).union hMM
      exact (Set.Ioo_infinite hab).not_finite (hAll.subset hcover)
    rcases exists_Ioo_subset_locPatternMP_of_infinite
        (S := S) (f := f) (a := a) (b := b) hf (by simpa [MP] using hMPInf) with
      ⟨u, v, huv, hpat⟩
    have hsub : Set.Ioo u v ⊆ Set.Ioo a b := by
      intro x hx
      exact mem_Ioo_of_locPattern (hpat x hx)
    refine ⟨u, v, huv, hsub, Or.inl ?_⟩
    exact strictMonoOn_of_locPattern_mp
      (fun x hx => locPattern_restrict_Ioo (hpat x hx) hx)

/-- Coste 2.2, second step: if no nontrivial subinterval is constant, then a smaller interval is
strictly increasing or strictly decreasing.  Continuity is deliberately left to the next stage. -/
theorem coste22_exists_strictMonotoneOn_Ioo
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hNoConst :
      ∀ u v : ℝ, Set.Ioo u v ⊆ Set.Ioo a b → u < v →
        ¬ Set.Subsingleton (f '' Set.Ioo u v)) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Ioo a b ∧
      (StrictMonoOn f (Set.Ioo u v) ∨ StrictAntiOn f (Set.Ioo u v)) := by
  rcases exists_injectiveOn_Ioo_of_no_const_subinterval
      (S := S) (f := f) (a := a) (b := b) hab hf hNoConst with
    ⟨c, d, hcd, hcdSub, hinj⟩
  have hfcd : DefinableMapOf S.Definable (Set.Ioo c d) f :=
    definableMapOf_restrict_Ioo_subset
      (S := S) (f := f) (a := a) (b := b) (u := c) (v := d) hcdSub hf
  rcases exists_strictMonoOn_or_strictAntiOn_Ioo_of_injOn
      (S := S) (f := f) (a := c) (b := d) hcd hfcd hinj with
    ⟨u, v, huv, huvSub, hmono⟩
  exact ⟨u, v, huv, huvSub.trans hcdSub, hmono⟩

end LeanOMIN
