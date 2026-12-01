import LeanOMIN.Chapter1.OrderedEndpoints
import Mathlib.Topology.Order.Monotone

open Set Filter Function
open scoped Topology

namespace LeanOMIN

/-- If a finite interval union lies to the right of a point and has
elements arbitrarily near it, the set contains an initial open interval. -/
theorem IsFiniteUnionOfBoundedIntervalsAndPoints.exists_Ioo_subset_of_small
    {F : Type*} [LinearOrder F] [DenselyOrdered F] {X : Set F} {a u : F}
    (hX : IsFiniteUnionOfBoundedIntervalsAndPoints X) (hu : a < u)
    (hAbove : ∀ x ∈ X, a < x) (hSmall : ∀ b > a, ∃ x ∈ X, x < b) :
    ∃ b > a, Ioo a b ⊆ X := by
  obtain ⟨pieces, rfl, hPieces⟩ := hX
  induction pieces with
  | nil =>
    obtain ⟨_, hx, _⟩ := hSmall u hu
    exact hx.elim
  | cons P L ih =>
    let tail := L.foldr (· ∪ ·) ∅
    have hHead : (∃ b > a, Ioo a b ⊆ P) ∨ ∃ b > a, ∀ x ∈ P, b ≤ x := by
      rcases hPieces P List.mem_cons_self with ⟨x, rfl⟩ | ⟨l, r, hlr, rfl⟩
      · exact Or.inr ⟨x, hAbove x (Or.inl (mem_singleton x)),
          fun y hy => (mem_singleton_iff.mp hy).ge⟩
      · have hal : a ≤ l := (isGLB_Ioo hlr).2 (fun x hx => (hAbove x (Or.inl hx)).le)
        rcases lt_or_eq_of_le hal with h | rfl
        · exact Or.inr ⟨l, h, fun _ hx => hx.1.le⟩
        · exact Or.inl ⟨r, hlr, Subset.rfl⟩
    rcases hHead with ⟨b, hb, hSub⟩ | ⟨b, hb, hBound⟩
    · exact ⟨b, hb, fun x hx => Or.inl (hSub hx)⟩
    · have hTailSmall (c : F) (hc : a < c) : ∃ x ∈ tail, x < c := by
        obtain ⟨x, hx, hxc⟩ := hSmall (min b c) (lt_min hb hc)
        exact ⟨x, hx.resolve_left (fun h => (hxc.trans_le (min_le_left _ _)).not_ge (hBound x h)),
          hxc.trans_le (min_le_right _ _)⟩
      obtain ⟨r, hr, hSub⟩ := ih (fun Q hQ => hPieces Q (List.mem_cons_of_mem _ hQ))
        (fun x hx => hAbove x (Or.inr hx)) hTailSmall
      exact ⟨r, hr, fun x hx => Or.inr (hSub hx)⟩

private theorem tendsto_nhdsGT_of_monotoneOn_of_isGLB {F G : Type*}
    [LinearOrder F] [TopologicalSpace F] [OrderTopology F]
    [LinearOrder G] [TopologicalSpace G] [OrderTopology G]
    {a b : F} {f : F → G} {L : G} (hab : a < b)
    (hMono : MonotoneOn f (Ioo a b)) (hL : IsGLB (f '' Ioo a b) L) :
    Tendsto f (𝓝[>] a) (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun r hr => ?_⟩
  · have hNear : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
    exact hNear.mono fun t ht => hl.trans_le (hL.1 (mem_image_of_mem f ht))
  · obtain ⟨_, ⟨t, ht, rfl⟩, _, hlt⟩ := hL.exists_between hr
    have hNear : ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a t := Ioo_mem_nhdsGT ht.1
    exact hNear.mono fun u hu =>
      (hMono ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2.le).trans_lt hlt

/-- Coordinatewise monotonicity on right-hand intervals, together with a
finite bounded interval decomposition of each coordinate image, gives a
right limit without Dedekind completeness. -/
theorem exists_rightLimit_of_coord_monotone_of_interval_decomp {F : Type*}
    [LinearOrder F] [DenselyOrdered F] [TopologicalSpace F] [OrderTopology F]
    {n : ℕ} {a : F} {γ : F → Fin n → F}
    (hGerms : ∀ i, ∃ r > a,
      (MonotoneOn (fun t => γ t i) (Ioo a r) ∨ AntitoneOn (fun t => γ t i) (Ioo a r)) ∧
        IsFiniteUnionOfBoundedIntervalsAndPoints ((fun t => γ t i) '' Ioo a r)) :
    ∃ x, Tendsto γ (𝓝[>] a) (𝓝 x) := by
  have hLim (i : Fin n) : ∃ x, Tendsto (fun t => γ t i) (𝓝[>] a) (𝓝 x) := by
    obtain ⟨r, hr, hMono, hRange⟩ := hGerms i
    obtain ⟨l, u, hL, hU⟩ := hRange.exists_endpoints ((nonempty_Ioo.mpr hr).image _)
    rcases hMono with hMono | hAnti
    · exact ⟨l, tendsto_nhdsGT_of_monotoneOn_of_isGLB hr hMono hL⟩
    · exact ⟨u, tendsto_nhdsGT_of_monotoneOn_of_isGLB (G := Fᵒᵈ) hr hAnti.dual_right hU⟩
  choose x hx using hLim
  exact ⟨x, tendsto_pi_nhds.mpr hx⟩

/-- Coste Exercise 6.14, for dense orders with their order topology.
The hypotheses on choice and coordinate germs are the parts supplied by
o-minimality. The compactness argument uses no completeness of the order. -/
theorem exists_pos_lowerBound_of_isClosed_of_smallValuePaths {F : Type*}
    [LinearOrder F] [DenselyOrdered F] [Zero F]
    [TopologicalSpace F] [OrderTopology F] {n : ℕ}
    {A : Set (Fin n → F)} {ψ : (Fin n → F) → F}
    (CurveDefinable : Set F → (F → Fin n → F) → Prop)
    (hClosed : IsClosed A)
    (hLocal : ∀ x ∈ A, ∃ c > (0 : F), ∀ᶠ y in 𝓝[A] x, c ≤ ψ y)
    (hChoice : (∀ x ∈ A, 0 < ψ x) → (∀ c > 0, ∃ x ∈ A, ψ x < c) →
      ∃ b > (0 : F), ∃ γ : F → Fin n → F, CurveDefinable (Ioo 0 b) γ ∧
        ∀ t ∈ Ioo 0 b, γ t ∈ A ∧ ψ (γ t) = t)
    (hGerms : ∀ {b : F} {γ : F → Fin n → F}, 0 < b → CurveDefinable (Ioo 0 b) γ →
      MapsTo γ (Ioo 0 b) A → ∀ i, ∃ r > (0 : F),
        (MonotoneOn (fun t => γ t i) (Ioo 0 r) ∨ AntitoneOn (fun t => γ t i) (Ioo 0 r)) ∧
          IsFiniteUnionOfBoundedIntervalsAndPoints ((fun t => γ t i) '' Ioo 0 r)) :
    ∃ c > (0 : F), ∀ x ∈ A, c ≤ ψ x := by
  by_contra hFail
  have hPos (x : Fin n → F) (hx : x ∈ A) : 0 < ψ x := by
    obtain ⟨c, hc, hNear⟩ := hLocal x hx
    have hAt : x ∈ {y | c ≤ ψ y} := mem_of_mem_nhdsWithin hx hNear
    exact hc.trans_le hAt
  have hSmall (c : F) (hc : 0 < c) : ∃ x ∈ A, ψ x < c := by
    by_contra hNo
    exact hFail ⟨c, hc, fun x hx => le_of_not_gt fun h => hNo ⟨x, hx, h⟩⟩
  obtain ⟨b, hb, γ, hγ, hRel⟩ := hChoice hPos hSmall
  letI : (𝓝[>] (0 : F)).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hb⟩
  have hMap : MapsTo γ (Ioo 0 b) A := fun _ ht => (hRel _ ht).1
  obtain ⟨x, hLim⟩ := exists_rightLimit_of_coord_monotone_of_interval_decomp (hGerms hb hγ hMap)
  have hJNear : ∀ᶠ t in 𝓝[>] (0 : F), t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hNear : ∀ᶠ t in 𝓝[>] (0 : F), γ t ∈ A := hJNear.mono fun _ ht => hMap ht
  have hx : x ∈ A := hClosed.mem_of_tendsto hLim hNear
  have hLim' : Tendsto γ (𝓝[>] (0 : F)) (𝓝[A] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim, hNear⟩
  obtain ⟨c, hc, hLower⟩ := hLocal x hx
  have hcNear : ∀ᶠ t in 𝓝[>] (0 : F), t < c :=
    nhdsWithin_le_nhds (Iio_mem_nhds hc)
  obtain ⟨t, htJ, htC, htLo⟩ := (hJNear.and (hcNear.and (hLim'.eventually hLower))).exists
  exact (not_lt_of_ge htLo) ((hRel t htJ).2.trans_lt htC)

/-- The order-generic lower bound in Exercise 6.14, with the path
constructed by fiber choice on a small interval in the value set. -/
theorem exists_pos_lowerBound_of_isClosed_of_fiberChoice {F : Type*}
    [LinearOrder F] [DenselyOrdered F] [Zero F] [TopologicalSpace F] [OrderTopology F] {n : ℕ}
    {A : Set (Fin n → F)} {ψ : (Fin n → F) → F} {u : F} (hu : 0 < u)
    (CurveDefinable : Set F → (F → Fin n → F) → Prop)
    (hClosed : IsClosed A)
    (hLocal : ∀ x ∈ A, ∃ c > (0 : F), ∀ᶠ y in 𝓝[A] x, c ≤ ψ y)
    (hValues : IsFiniteUnionOfBoundedIntervalsAndPoints (Ioo 0 u ∩ (ψ '' A)))
    (hChoice : ∀ b > (0 : F), Ioo 0 b ⊆ ψ '' A →
      ∃ γ : F → Fin n → F, CurveDefinable (Ioo 0 b) γ ∧
        ∀ t ∈ Ioo 0 b, γ t ∈ A ∧ ψ (γ t) = t)
    (hGerms : ∀ {b : F} {γ : F → Fin n → F}, 0 < b → CurveDefinable (Ioo 0 b) γ →
      MapsTo γ (Ioo 0 b) A → ∀ i, ∃ r > (0 : F),
        (MonotoneOn (fun t => γ t i) (Ioo 0 r) ∨ AntitoneOn (fun t => γ t i) (Ioo 0 r)) ∧
          IsFiniteUnionOfBoundedIntervalsAndPoints ((fun t => γ t i) '' Ioo 0 r)) :
    ∃ c > (0 : F), ∀ x ∈ A, c ≤ ψ x := by
  refine exists_pos_lowerBound_of_isClosed_of_smallValuePaths CurveDefinable hClosed hLocal ?_ hGerms
  intro hPos hSmall
  have hValueSmall (b : F) (hb : 0 < b) : ∃ t ∈ Ioo 0 u ∩ (ψ '' A), t < b := by
    obtain ⟨x, hx, hxb⟩ := hSmall (min u b) (lt_min hu hb)
    exact ⟨ψ x, ⟨⟨hPos x hx, hxb.trans_le (min_le_left _ _)⟩, mem_image_of_mem ψ hx⟩,
      hxb.trans_le (min_le_right _ _)⟩
  obtain ⟨b, hb, hSub⟩ := hValues.exists_Ioo_subset_of_small hu (fun _ hx => hx.1.1) hValueSmall
  obtain ⟨γ, hγ, hRel⟩ := hChoice b hb (hSub.trans inter_subset_right)
  exact ⟨b, hb, γ, hγ, hRel⟩

end LeanOMIN
