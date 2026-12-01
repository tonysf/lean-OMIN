import LeanOMIN.Chapter4.CompactRelation
import LeanOMIN.Chapter4.FiniteFiberFrontier
import LeanOMIN.Ominimal.LinearAlgebra

open Set Function

namespace LeanOMIN

/-- All closed vertical intervals between two functions on a base. -/
def closedVerticalBand {X : Type*} (A : Set X) (l u : X → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ Icc (l p.1) (u p.1)}

theorem isCompact_closedVerticalBand {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} {l u : X → ℝ} (hA : IsCompact A) (hl : ContinuousOn l A) (hu : ContinuousOn u A) :
    IsCompact (closedVerticalBand A l u) := by
  let D : Set (X × ℝ) := A ×ˢ univ
  have hD : IsClosed D := hA.isClosed.prod isClosed_univ
  have hL : ContinuousOn (l ∘ Prod.fst) D := hl.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hU : ContinuousOn (u ∘ Prod.fst) D := hu.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hT : ContinuousOn (@Prod.snd X ℝ) D := continuous_snd.continuousOn
  have hClosed : IsClosed (closedVerticalBand A l u) := by
    convert (hD.isClosed_le hL hT).inter (hD.isClosed_le hT hU) using 1
    ext x
    simp only [closedVerticalBand, D, mem_inter_iff, mem_setOf_eq, mem_prod, mem_univ, and_true,
      mem_Icc, Function.comp_apply]
    tauto
  obtain ⟨a, ha⟩ := (hA.image_of_continuousOn hl).bddBelow
  obtain ⟨b, hb⟩ := (hA.image_of_continuousOn hu).bddAbove
  refine (hA.prod (isCompact_Icc : IsCompact (Icc a b))).of_isClosed_subset hClosed ?_
  rintro ⟨x, t⟩ ⟨hx, hxt⟩
  exact ⟨hx, (ha (mem_image_of_mem l hx)).trans hxt.1, hxt.2.trans (hb (mem_image_of_mem u hx))⟩

private theorem existsUnique_proportionalHeight {l u l' u' r : ℝ}
    (hlu : l ≤ u) (hlu' : l' ≤ u') (hEq : l = u ↔ l' = u') (hr : r ∈ Icc l u) :
    ∃! t, t ∈ Icc l' u' ∧ (u - l) * (t - l') = (u' - l') * (r - l) := by
  by_cases h : l = u
  · have h' : l' = u' := hEq.mp h
    subst u
    subst u'
    refine ⟨l', ⟨⟨le_rfl, le_rfl⟩, by simp⟩, ?_⟩
    exact fun t ht => le_antisymm ht.1.2 ht.1.1
  have hWidth : 0 < u - l := sub_pos.mpr (hlu.lt_of_ne h)
  let a := (r - l) / (u - l)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr.1) hWidth.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hWidth).mpr (by linarith [hr.2])
  let t := l' + a * (u' - l')
  have htI : t ∈ Icc l' u' := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg ha0 (sub_nonneg.mpr hlu')), ?_⟩
    have hm := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hlu')
    dsimp [t]
    linarith
  have htEq : (u - l) * (t - l') = (u' - l') * (r - l) := by
    calc
      _ = (u' - l') * (a * (u - l)) := by dsimp [t]; ring
      _ = _ := by rw [show a * (u - l) = r - l by exact div_mul_cancel₀ _ hWidth.ne']
  refine ⟨t, ⟨htI, htEq⟩, ?_⟩
  intro t' ht'
  have he := mul_left_cancel₀ hWidth.ne' (ht'.2.trans htEq.symm)
  linarith

private def bandCorrespondence {X : Type*} (A : Set X) (l u l' u' : X → ℝ) :
    Set ((X × ℝ) × (X × ℝ)) :=
  {p | p.1 ∈ closedVerticalBand A l u ∧ p.2 ∈ closedVerticalBand A l' u' ∧
    p.1.1 = p.2.1 ∧
    (u p.1.1 - l p.1.1) * (p.2.2 - l' p.2.1) =
      (u' p.2.1 - l' p.2.1) * (p.1.2 - l p.1.1)}

private theorem bandCorrespondence_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} {l u l' u' : X → ℝ} (hA : IsCompact A)
    (hl : ContinuousOn l A) (hu : ContinuousOn u A) (hl' : ContinuousOn l' A) (hu' : ContinuousOn u' A) :
    IsCompact (bandCorrespondence A l u l' u') := by
  let T := (X × ℝ) × (X × ℝ)
  let P := closedVerticalBand A l u ×ˢ closedVerticalBand A l' u'
  let X₁ (p : T) := p.1.1
  let X₂ (p : T) := p.2.1
  let h₁ (p : T) := p.1.2
  let h₂ (p : T) := p.2.2
  have hP : IsCompact P :=
    (isCompact_closedVerticalBand hA hl hu).prod (isCompact_closedVerticalBand hA hl' hu')
  have hSub : bandCorrespondence A l u l' u' ⊆ P := fun _ h => ⟨h.1, h.2.1⟩
  have hX₁ : Continuous X₁ := continuous_fst.fst
  have hX₂ : Continuous X₂ := continuous_snd.fst
  have hh₁ : Continuous h₁ := continuous_fst.snd
  have hh₂ : Continuous h₂ := continuous_snd.snd
  have h₁A : MapsTo X₁ P A := fun _ h => h.1.1
  have h₂A : MapsTo X₂ P A := fun _ h => h.2.1
  have hL := hl.comp hX₁.continuousOn h₁A
  have hU := hu.comp hX₁.continuousOn h₁A
  have hL' := hl'.comp hX₂.continuousOn h₂A
  have hU' := hu'.comp hX₂.continuousOn h₂A
  let L (p : T) := (u (X₁ p) - l (X₁ p)) * (h₂ p - l' (X₂ p))
  let R (p : T) := (u' (X₂ p) - l' (X₂ p)) * (h₁ p - l (X₁ p))
  have hLcont : ContinuousOn L P := (hU.sub hL).mul (hh₂.continuousOn.sub hL')
  have hRcont : ContinuousOn R P := (hU'.sub hL').mul (hh₁.continuousOn.sub hL)
  have hClosedL : IsClosed (P ∩ {p | L p = R p}) := by
    have h := (hLcont.prodMk hRcont).preimage_isClosed_of_isClosed hP.isClosed
      (isClosed_diagonal : IsClosed (diagonal ℝ))
    exact h
  have hClosedX : IsClosed {p | X₁ p = X₂ p} := isClosed_eq hX₁ hX₂
  apply hP.of_isClosed_subset ?_ hSub
  convert hClosedL.inter hClosedX using 1
  ext p
  simp only [bandCorrespondence, P, X₁, X₂, h₁, h₂, L, R, mem_inter_iff, mem_setOf_eq, mem_prod]
  tauto

private theorem bandCorrespondence_bijOn_fst {X : Type*} {A : Set X} {l u l' u' : X → ℝ}
    (hlu : ∀ x ∈ A, l x ≤ u x) (hlu' : ∀ x ∈ A, l' x ≤ u' x)
    (hEq : ∀ x ∈ A, l x = u x ↔ l' x = u' x) :
    BijOn Prod.fst (bandCorrespondence A l u l' u') (closedVerticalBand A l u) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · rintro ⟨⟨x, r⟩, ⟨y, t⟩⟩ hr ⟨⟨z, r'⟩, ⟨w, t'⟩⟩ hr' hProj
    have hxz : x = z := congrArg Prod.fst hProj
    have hrr : r = r' := congrArg Prod.snd hProj
    have hxy : x = y := hr.2.2.1
    have hxw : x = w := hxz.trans hr'.2.2.1
    subst z
    subst r'
    subst y
    subst w
    have hx : x ∈ A := hr.1.1
    obtain ⟨c, _, hc⟩ := existsUnique_proportionalHeight (hlu x hx) (hlu' x hx) (hEq x hx) hr.1.2
    have he : t = t' := (hc t ⟨hr.2.1.2, hr.2.2.2⟩).trans (hc t' ⟨hr'.2.1.2, hr'.2.2.2⟩).symm
    rw [he]
  · rintro ⟨x, r⟩ ⟨hx, hr⟩
    obtain ⟨t, ht, _⟩ := existsUnique_proportionalHeight (hlu x hx) (hlu' x hx) (hEq x hx) hr
    exact ⟨((x, r), (x, t)), ⟨⟨hx, hr⟩, ⟨hx, ht.1⟩, rfl, ht.2⟩, rfl⟩

private theorem bandCorrespondence_bijOn_snd {X : Type*} {A : Set X} {l u l' u' : X → ℝ}
    (hlu : ∀ x ∈ A, l x ≤ u x) (hlu' : ∀ x ∈ A, l' x ≤ u' x)
    (hEq : ∀ x ∈ A, l x = u x ↔ l' x = u' x) :
    BijOn Prod.snd (bandCorrespondence A l u l' u') (closedVerticalBand A l' u') := by
  have h := bandCorrespondence_bijOn_fst hlu' hlu (fun x hx => (hEq x hx).symm)
  have hSwap : ∀ p : (X × ℝ) × (X × ℝ),
      p ∈ bandCorrespondence A l u l' u' ↔ p.swap ∈ bandCorrespondence A l' u' l u := by
    intro p
    simp only [bandCorrespondence, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
    tauto
  refine ⟨fun _ hr => h.mapsTo ((hSwap _).mp hr), ?_, ?_⟩
  · intro p hp q hq he
    exact Prod.swap_injective (h.injOn ((hSwap _).mp hp) ((hSwap _).mp hq) he)
  · intro q hq
    obtain ⟨p, hp, he⟩ := h.surjOn hq
    exact ⟨p.swap, (hSwap _).mpr (by simpa only [Prod.swap_swap] using hp), he⟩

/-- Two continuous closed bands over a compact base with the same collapse
locus are homeomorphic by a map affine on every vertical interval. -/
theorem exists_continuousOn_equiv_closedVerticalBands {X : Type*} [TopologicalSpace X]
    [T2Space X] [Inhabited X] {A : Set X} {l u l' u' : X → ℝ}
    (hA : IsCompact A) (hl : ContinuousOn l A) (hu : ContinuousOn u A)
    (hl' : ContinuousOn l' A) (hu' : ContinuousOn u' A)
    (hlu : ∀ x ∈ A, l x ≤ u x) (hlu' : ∀ x ∈ A, l' x ≤ u' x)
    (hEq : ∀ x ∈ A, l x = u x ↔ l' x = u' x) :
    ∃ g : X × ℝ → X × ℝ, ContinuousOn g (closedVerticalBand A l u) ∧
      BijOn g (closedVerticalBand A l u) (closedVerticalBand A l' u') ∧
      rawGraph (closedVerticalBand A l u) g = bandCorrespondence A l u l' u' := by
  obtain ⟨g, hg, hGraph⟩ := exists_continuousOn_of_compact_bijective_fst
    (bandCorrespondence_compact hA hl hu hl' hu') (bandCorrespondence_bijOn_fst hlu hlu' hEq)
  refine ⟨g, hg, bijOn_of_bijective_snd_rawGraph ?_, hGraph⟩
  rw [hGraph]
  exact bandCorrespondence_bijOn_snd hlu hlu' hEq

private theorem OMinStructure.definable_le_of_scalarMaps (S : OMinStructure)
    {α : Type} [RnEncoding α] {D : Set α} {f g : α → ℝ}
    (hD : DefinableSetOf S.Definable D) (hf : S.DefinableMap D f) (hg : S.DefinableMap D g) :
    DefinableSetOf S.Definable {x ∈ D | f x ≤ g x} := by
  change S.Definable (encodeSet α _)
  convert S.definable_inter hD (S.definable_compl (S.definable_lt_of_definableMaps hg hf)) using 1
  ext z
  let x := (RnEncoding.equiv (α := α)).symm z
  change (x ∈ D ∧ f x ≤ g x) ↔ x ∈ D ∧ ¬ (x ∈ D ∧ g x < f x)
  rw [← not_lt]
  tauto

theorem OMinStructure.definableClosedVerticalBand (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {l u : Rn n → ℝ} (hA : S.Definable A)
    (hl : S.DefinableMap A l) (hu : S.DefinableMap A u) :
    DefinableSetOf S.Definable (closedVerticalBand A l u) := by
  let P : Set (Rn n × ℝ) := A ×ˢ univ
  have hP : DefinableSetOf S.Definable P := S.definable_prod hA S.definable_univ
  have hx : S.DefinableMap P Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hP
  have htAll : S.DefinableMap (univ : Set (Rn n × ℝ)) Prod.snd :=
    S.definableCoordinateEval (Fin.last n)
  have ht : S.DefinableMap P Prod.snd := S.definable_restrict (subset_univ _) hP htAll
  have hL : S.DefinableMap P (l ∘ Prod.fst) := S.definable_comp hx hl (fun _ hp => hp.1)
  have hU : S.DefinableMap P (u ∘ Prod.fst) := S.definable_comp hx hu (fun _ hp => hp.1)
  change S.Definable (encodeSet (Rn n × ℝ) _)
  convert S.definable_inter (S.definable_le_of_scalarMaps hP hL ht)
    (S.definable_le_of_scalarMaps hP ht hU) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn n × ℝ)).symm z
  change (p.1 ∈ A ∧ l p.1 ≤ p.2 ∧ p.2 ≤ u p.1) ↔
    (p ∈ P ∧ l p.1 ≤ p.2) ∧ (p ∈ P ∧ p.2 ≤ u p.1)
  simp only [P, mem_prod, mem_univ, and_true]
  tauto

private theorem OMinStructure.definable_bandCorrespondence (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {l u l' u' : Rn n → ℝ} (hA : S.Definable A)
    (hl : S.DefinableMap A l) (hu : S.DefinableMap A u)
    (hl' : S.DefinableMap A l') (hu' : S.DefinableMap A u') :
    DefinableSetOf S.Definable (bandCorrespondence A l u l' u') := by
  let T := (Rn n × ℝ) × (Rn n × ℝ)
  let P : Set T := closedVerticalBand A l u ×ˢ closedVerticalBand A l' u'
  let X₁ (p : T) := p.1.1
  let X₂ (p : T) := p.2.1
  let r (p : T) := p.1.2
  let t (p : T) := p.2.2
  have hP : DefinableSetOf S.Definable P :=
    S.definable_prod (S.definableClosedVerticalBand hA hl hu) (S.definableClosedVerticalBand hA hl' hu')
  have hX₁ : S.DefinableMap P X₁ := S.definableMap_coordinateEmbedding
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (n + 1))) hP
  have hX₂ : S.DefinableMap P X₂ := S.definableMap_coordinateEmbedding
    ((Fin.castAddEmb 1).trans (Fin.natAddEmb (n + 1))) hP
  have hrAll : S.DefinableMap univ r := S.definableCoordinateEval (Fin.castAdd (n + 1) (Fin.last n))
  have htAll : S.DefinableMap univ t := S.definableCoordinateEval (Fin.last (n + 1 + n))
  have hr := S.definable_restrict (subset_univ _) hP hrAll
  have ht := S.definable_restrict (subset_univ _) hP htAll
  have h₁A : MapsTo X₁ P A := fun _ h => h.1.1
  have h₂A : MapsTo X₂ P A := fun _ h => h.2.1
  have hL := S.definable_comp hX₁ hl h₁A
  have hU := S.definable_comp hX₁ hu h₁A
  have hL' := S.definable_comp hX₂ hl' h₂A
  have hU' := S.definable_comp hX₂ hu' h₂A
  have hScaled := S.definable_eq_of_definableMaps
    (OMinStructure.definableMap_mul (OMinStructure.definableMap_sub hU hL)
      (OMinStructure.definableMap_sub ht hL'))
    (OMinStructure.definableMap_mul (OMinStructure.definableMap_sub hU' hL')
      (OMinStructure.definableMap_sub hr hL))
  have hBase := S.definable_eq_of_definableMaps
    (S.definableMap_dist hX₁ hX₂) (S.definable_const P (0 : ℝ) hP)
  change S.Definable (encodeSet T _)
  convert S.definable_inter hScaled hBase using 1
  ext z
  let p := (RnEncoding.equiv (α := T)).symm z
  let L := (u (X₁ p) - l (X₁ p)) * (t p - l' (X₂ p))
  let R := (u' (X₂ p) - l' (X₂ p)) * (r p - l (X₁ p))
  change (p.1 ∈ closedVerticalBand A l u ∧ p.2 ∈ closedVerticalBand A l' u' ∧ X₁ p = X₂ p ∧ L = R) ↔
    (p ∈ P ∧ L = R) ∧ p ∈ P ∧ dist (X₁ p) (X₂ p) = 0
  rw [dist_eq_zero]
  change (p.1 ∈ closedVerticalBand A l u ∧ p.2 ∈ closedVerticalBand A l' u' ∧ X₁ p = X₂ p ∧ L = R) ↔
    ((p.1 ∈ closedVerticalBand A l u ∧ p.2 ∈ closedVerticalBand A l' u') ∧ L = R) ∧
      (p.1 ∈ closedVerticalBand A l u ∧ p.2 ∈ closedVerticalBand A l' u') ∧ X₁ p = X₂ p
  tauto

/-- The fiberwise affine comparison of closed definable bands over a compact
base is a definable continuous bijection when their collapse loci agree. -/
theorem OMinStructure.exists_definable_equiv_closedVerticalBands (S : OMinStructure)
    {n : ℕ} {A : Set (Rn n)} {l u l' u' : Rn n → ℝ} (hA : S.Definable A)
    (hCompact : IsCompact A) (hl : S.DefinableMap A l) (hu : S.DefinableMap A u)
    (hl' : S.DefinableMap A l') (hu' : S.DefinableMap A u')
    (hlc : ContinuousOn l A) (huc : ContinuousOn u A)
    (hlc' : ContinuousOn l' A) (huc' : ContinuousOn u' A)
    (hlu : ∀ x ∈ A, l x ≤ u x) (hlu' : ∀ x ∈ A, l' x ≤ u' x)
    (hEq : ∀ x ∈ A, l x = u x ↔ l' x = u' x) :
    ∃ g : Rn n × ℝ → Rn n × ℝ,
      S.DefinableMap (closedVerticalBand A l u) g ∧ ContinuousOn g (closedVerticalBand A l u) ∧
      BijOn g (closedVerticalBand A l u) (closedVerticalBand A l' u') ∧
      (∀ p ∈ closedVerticalBand A l u, (g p).1 = p.1) ∧
      ∀ x ∈ A, g (x, l x) = (x, l' x) ∧ g (x, u x) = (x, u' x) := by
  obtain ⟨g, hg, hBij, hGraph⟩ :=
    exists_continuousOn_equiv_closedVerticalBands hCompact hlc huc hlc' huc' hlu hlu' hEq
  have hDef : S.DefinableMap (closedVerticalBand A l u) g := by
    change DefinableSetOf S.Definable (rawGraph (closedVerticalBand A l u) g)
    rw [hGraph]
    exact S.definable_bandCorrespondence hA hl hu hl' hu'
  refine ⟨g, hDef, hg, hBij, ?_, ?_⟩
  · intro p hp
    have hMem : (p, g p) ∈ bandCorrespondence A l u l' u' := hGraph ▸ ⟨hp, rfl⟩
    exact hMem.2.2.1.symm
  · intro x hx
    have hLo : ((x, l x), (x, l' x)) ∈ bandCorrespondence A l u l' u' :=
      ⟨⟨hx, left_mem_Icc.mpr (hlu x hx)⟩, ⟨hx, left_mem_Icc.mpr (hlu' x hx)⟩, rfl, by simp⟩
    have hHi : ((x, u x), (x, u' x)) ∈ bandCorrespondence A l u l' u' :=
      ⟨⟨hx, right_mem_Icc.mpr (hlu x hx)⟩, ⟨hx, right_mem_Icc.mpr (hlu' x hx)⟩,
        rfl, mul_comm _ _⟩
    have hlo := (hGraph.symm ▸ hLo : ((x, l x), (x, l' x)) ∈ rawGraph (closedVerticalBand A l u) g).2
    have hhi := (hGraph.symm ▸ hHi : ((x, u x), (x, u' x)) ∈ rawGraph (closedVerticalBand A l u) g).2
    exact ⟨hlo.symm, hhi.symm⟩

end LeanOMIN
