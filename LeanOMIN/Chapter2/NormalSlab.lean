import LeanOMIN.Chapter2.NormalFibers
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

open Set

namespace LeanOMIN

/-- The slab over the ball of radius `d` has exactly one member in each fiber inside
the vertical ball of radius `r`. Those members stay in a smaller closed ball of radius `s`,
and the closure introduces no new points inside the slab. -/
def normalSlab {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) (t d s r : ℝ) : Prop :=
  0 < d ∧ 0 < s ∧ s < r ∧
    (∀ y ∈ Metric.ball x d, ∃! u : ℝ,
      u ∈ Metric.ball t r ∧ Fin.append y (scalarToRn1 u) ∈ A) ∧
    (∀ y ∈ Metric.ball x d, ∀ u ∈ Metric.ball t r,
      Fin.append y (scalarToRn1 u) ∈ A → u ∈ Metric.closedBall t s) ∧
    ∀ y ∈ Metric.ball x d, ∀ u ∈ Metric.ball t r,
      Fin.append y (scalarToRn1 u) ∈ closure A → Fin.append y (scalarToRn1 u) ∈ A

private def slabCoordinates (m : ℕ) : (Rn m × ℝ) ≃ₜ Rn (m + 1) :=
  let e : ℝ ≃ₜ Rn 1 :=
    ⟨realEquivRn1, continuous_pi fun _ => continuous_id, continuous_apply 0⟩
  (Homeomorph.prodCongr (Homeomorph.refl _) e).trans (Fin.appendHomeomorph m 1)

private theorem mem_closure_in_slab {m : ℕ} {A : Set (Rn (m + 1))}
    {U : Set (Rn m)} (hU : IsOpen U) {f : Rn m → ℝ} (hcont : ContinuousOn f U)
    {t r : ℝ} (hgraph : ∀ y ∈ U, ∀ u ∈ Metric.ball t r,
      Fin.append y (scalarToRn1 u) ∈ A ↔ u = f y) {y : Rn m} {u : ℝ}
    (hy : y ∈ U) (hu : u ∈ Metric.ball t r)
    (hcl : Fin.append y (scalarToRn1 u) ∈ closure A) :
    Fin.append y (scalarToRn1 u) ∈ A := by
  apply (hgraph y hy u hu).mpr
  by_contra hne
  let slab := U ×ˢ Metric.ball t r
  let mismatch := slab ∩ (fun p : Rn m × ℝ => (p.2, f p.1)) ⁻¹' {p | p.1 ≠ p.2}
  have hpair : ContinuousOn (fun p : Rn m × ℝ => (p.2, f p.1)) slab :=
    continuous_snd.continuousOn.prodMk
      (hcont.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have hOpen : IsOpen mismatch := hpair.isOpen_inter_preimage (hU.prod Metric.isOpen_ball)
    (isClosed_eq (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd).isOpen_compl
  have hcl' : (y, u) ∈ closure (slabCoordinates m ⁻¹' A) := by
    rw [← (slabCoordinates m).preimage_closure]
    exact hcl
  obtain ⟨⟨z, v⟩, hmiss, hmem⟩ := mem_closure_iff_nhds.mp hcl' mismatch
    (hOpen.mem_nhds (show (y, u) ∈ mismatch from ⟨⟨hy, hu⟩, hne⟩))
  exact hmiss.2 ((hgraph z hmiss.1.1 v hmiss.1.2).mp hmem)

private theorem not_mem_closure_of_empty_slab {m : ℕ} {A : Set (Rn (m + 1))}
    {U : Set (Rn m)} (hU : IsOpen U) {x : Rn m} (hx : x ∈ U) {t r : ℝ} (hr : 0 < r)
    (hempty : ∀ y ∈ U, ∀ u ∈ Metric.ball t r, Fin.append y (scalarToRn1 u) ∉ A) :
    Fin.append x (scalarToRn1 t) ∉ closure A := by
  intro hcl
  have hcl' : (x, t) ∈ closure (slabCoordinates m ⁻¹' A) := by
    rw [← (slabCoordinates m).preimage_closure]
    exact hcl
  obtain ⟨⟨y, u⟩, hSlab, hmem⟩ := mem_closure_iff_nhds.mp hcl' (U ×ˢ Metric.ball t r)
    ((hU.prod Metric.isOpen_ball).mem_nhds ⟨hx, Metric.mem_ball_self hr⟩)
  exact hempty y hSlab.1 u hSlab.2 hmem

private theorem normalFiberPoint_of_not_mem_closure {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} (h : Fin.append x (scalarToRn1 t) ∉ closure A) :
    normalFiberPoint A x t := by
  let openCompl := slabCoordinates m ⁻¹' (closure A)ᶜ
  have hOpen : IsOpen openCompl :=
    isClosed_closure.isOpen_compl.preimage (slabCoordinates m).continuous
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp (hOpen.mem_nhds
    (show (x, t) ∈ openCompl from h))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨B, hBU, hB, hxB⟩ := mem_nhds_iff.mp hU
  refine ⟨B, r, hB, hxB, hr, Or.inl ?_⟩
  intro y hy u hu hmem
  have hIn : (y, u) ∈ openCompl := hsub ⟨hBU hy, hball hu⟩
  exact hIn (subset_closure hmem)

private theorem normalFiberPoint_of_normalSlab {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t d s r : ℝ} (h : normalSlab A x t d s r) : normalFiberPoint A x t := by
  classical
  obtain ⟨hd, hs, hsr, hUnique, hInner, hClosure⟩ := h
  let B := Metric.ball x d
  let K := Metric.closedBall t s
  have hK : IsCompact K := by
    change IsCompact (Metric.closedBall t s)
    rw [Real.closedBall_eq_Icc]
    exact isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose g hg using fun y : B => hUnique y.val y.property
  have hgK (y : B) : g y ∈ K := hInner y y.property _ (hg y).1.1 (hg y).1.2
  let e : B × K → Rn (m + 1) := fun p => slabCoordinates m (p.1.val, p.2.val)
  have he : Continuous e := (slabCoordinates m).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let graph := e ⁻¹' closure A
  have hgraph : IsClosed graph := isClosed_closure.preimage he
  have hgraphIff (p : B × K) : p ∈ graph ↔ p.2.val = g p.1 := by
    have hp : p.2.val ∈ Metric.ball t r := Metric.closedBall_subset_ball hsr p.2.property
    constructor
    · intro hpG
      exact (hg p.1).2 p.2.val ⟨hp, hClosure p.1 p.1.property p.2 hp hpG⟩
    · intro heq
      change Fin.append p.1.val (scalarToRn1 p.2.val) ∈ closure A
      rw [heq]
      exact subset_closure (hg p.1).1.2
  -- The graph is closed in the product with the compact smaller ball. Projecting its
  -- intersection with a closed vertical set proves continuity by closed preimages.
  have hgCont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro C hC
    let restricted := graph ∩ (fun p : B × K => p.2.val) ⁻¹' C
    have hrestricted : IsClosed restricted :=
      hgraph.inter (hC.preimage (continuous_subtype_val.comp continuous_snd))
    have hproj := isClosedMap_fst_of_compactSpace restricted hrestricted
    convert hproj using 1
    ext y
    constructor
    · intro hy
      refine ⟨(y, ⟨g y, hgK y⟩), ⟨?_, hy⟩, rfl⟩
      exact (hgraphIff _).mpr rfl
    · rintro ⟨⟨y, u⟩, ⟨hG, hu⟩, rfl⟩
      change g y ∈ C
      rw [← (hgraphIff (y, u)).mp hG]
      exact hu
  let f (y : Rn m) : ℝ := if hy : y ∈ B then g ⟨y, hy⟩ else 0
  have hf (y : B) : f y = g y := dif_pos y.property
  refine ⟨B, r, Metric.isOpen_ball, Metric.mem_ball_self hd, hs.trans hsr,
    Or.inr ⟨f, ?_, ?_, ?_⟩⟩
  · exact continuousOn_iff_continuous_restrict.mpr (hgCont.congr fun y => (hf y).symm)
  · intro y hy
    rw [hf ⟨y, hy⟩]
    exact (hg ⟨y, hy⟩).1.1
  · intro y hy u hu
    rw [hf ⟨y, hy⟩]
    refine ⟨fun hmem => (hg ⟨y, hy⟩).2 u ⟨hu, hmem⟩, ?_⟩
    rintro rfl
    exact (hg ⟨y, hy⟩).1.2

/-- A normal point either lies outside the closure or has a slab characterized by
uniqueness, an inner bound and agreement with the closure. -/
theorem normalFiberPoint_iff {m : ℕ} {A : Set (Rn (m + 1))} {x : Rn m} {t : ℝ} :
    normalFiberPoint A x t ↔ Fin.append x (scalarToRn1 t) ∉ closure A ∨
      (Fin.append x (scalarToRn1 t) ∈ A ∧ ∃ d s r : ℝ, normalSlab A x t d s r) := by
  constructor
  · rintro ⟨U, r, hU, hx, hr, hempty | ⟨f, hcont, hmap, hgraph⟩⟩
    · exact Or.inl (not_mem_closure_of_empty_slab hU hx hr hempty)
    by_cases hmem : Fin.append x (scalarToRn1 t) ∈ A
    · right
      have hfx : f x = t := ((hgraph x hx t (Metric.mem_ball_self hr)).mp hmem).symm
      let s := r / 2
      have hs : 0 < s := half_pos hr
      let V := U ∩ f ⁻¹' Metric.ball t s
      have hV : IsOpen V := hcont.isOpen_inter_preimage hU Metric.isOpen_ball
      have hxV : x ∈ V := ⟨hx, by
        change f x ∈ Metric.ball t s
        rw [hfx]
        exact Metric.mem_ball_self hs⟩
      obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.mp hV x hxV
      refine ⟨hmem, d, s, r, hd, hs, half_lt_self hr, ?_, ?_, ?_⟩
      · intro y hy
        have hyU := (hB hy).1
        refine ⟨f y, ⟨hmap hyU, (hgraph y hyU (f y) (hmap hyU)).mpr rfl⟩, ?_⟩
        exact fun u hu => (hgraph y hyU u hu.1).mp hu.2
      · intro y hy u hu hmem'
        rw [(hgraph y (hB hy).1 u hu).mp hmem']
        exact Metric.ball_subset_closedBall (hB hy).2
      · exact fun _ hy _ hu hcl => mem_closure_in_slab hU hcont hgraph (hB hy).1 hu hcl
    · exact Or.inl (fun hc => hmem (mem_closure_in_slab hU hcont hgraph hx (Metric.mem_ball_self hr) hc))
  · rintro (h | ⟨_, d, s, r, h⟩)
    · exact normalFiberPoint_of_not_mem_closure h
    · exact normalFiberPoint_of_normalSlab h

/-- Every point of a normal slab is normal, so the normal points form an open set. -/
theorem isOpen_normalFiberPoints {m : ℕ} (A : Set (Rn (m + 1))) :
    IsOpen {p : Rn m × ℝ | normalFiberPoint A p.1 p.2} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, t⟩ ⟨U, r, hU, hx, hr, hlocal⟩
  refine ⟨U ×ˢ Metric.ball t r, ?_, hU.prod Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hr⟩⟩
  rintro ⟨y, u⟩ ⟨hy, hu⟩
  obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball u hu
  rcases hlocal with hempty | ⟨f, hf, _, hgraph⟩
  · exact ⟨U, δ, hU, hy, hδ, Or.inl fun z hz v hv => hempty z hz v (hsmall hv)⟩
  by_cases hvalue : u = f y
  · let V := U ∩ f ⁻¹' Metric.ball u δ
    have hV : IsOpen V := hf.isOpen_inter_preimage hU Metric.isOpen_ball
    have hyV : y ∈ V := ⟨hy, hvalue ▸ Metric.mem_ball_self hδ⟩
    refine ⟨V, δ, hV, hyV, hδ, Or.inr ⟨f, hf.mono inter_subset_left, ?_, ?_⟩⟩
    · exact fun _ hz => hz.2
    · exact fun z hz v hv => hgraph z hz.1 v (hsmall hv)
  · exact normalFiberPoint_of_not_mem_closure fun hc =>
      hvalue ((hgraph y hy u hu).mp (mem_closure_in_slab hU hf hgraph hy hu hc))

end LeanOMIN
