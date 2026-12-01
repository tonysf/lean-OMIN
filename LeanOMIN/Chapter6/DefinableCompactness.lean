import LeanOMIN.Chapter2.VerticalMonotonicity
import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Ominimal.ProductMaps
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Monotone

open Set Filter Function
open scoped Topology

namespace LeanOMIN.OMinStructure

/-- Every bounded definable curve on a right-hand interval has a real
right limit. Each coordinate has a bounded monotone germ. -/
theorem exists_rightLimit_of_bounded_definable_curve (S : OMinStructure) {n : ℕ}
    {a b : ℝ} (hab : a < b) {γ : ℝ → Rn n} (hγ : S.DefinableMap (Ioo a b) γ)
    (hBound : Bornology.IsBounded (γ '' Ioo a b)) :
    ∃ x, Tendsto γ (𝓝[>] a) (𝓝 x) := by
  have hLim (i : Fin n) : ∃ L, Tendsto (fun t => γ t i) (𝓝[>] a) (𝓝 L) := by
    let f (t : ℝ) := γ t i
    obtain ⟨r, hr, _, hMono⟩ :=
      exists_initialContinuousMonotoneInterval hab (S.definableMap_coordinate hγ i)
    have hR : (Ioo a r).Nonempty := nonempty_Ioo.mpr hr.1
    have hEval : Bornology.IsBounded (f '' Ioo a r) := by
      apply (Bornology.IsBounded.image_eval (s := γ '' Ioo a b) hBound i).subset
      rintro _ ⟨t, ht, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem γ ⟨ht.1, ht.2.trans_le hr.2⟩)
    rcases hMono with hMono | hAnti
    · exact ⟨_, hMono.tendsto_nhdsWithin_Ioo_right hR hEval.bddBelow⟩
    · exact ⟨_, hAnti.tendsto_nhdsWithin_Ioo_right hR hEval.bddAbove⟩
  choose x hx using hLim
  exact ⟨x, tendsto_pi_nhds.mpr hx⟩

/-- Coste Exercise 6.14, choice of path. If the positive values of a
definable map approach zero, a continuous definable path realizes every
sufficiently small positive value. -/
theorem exists_definable_path_realizing_small_positive_values (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {ψ : Rn n → ℝ} (hA : S.Definable A) (hψ : S.DefinableMap A ψ)
    (hPos : ∀ x ∈ A, 0 < ψ x) (hSmall : ∀ c > 0, ∃ x ∈ A, ψ x < c) :
    ∃ b > (0 : ℝ), ∃ γ : ℝ → Rn n, S.DefinableMap (Ioo 0 b) γ ∧ ContinuousOn γ (Ioo 0 b) ∧
      ∀ t ∈ Ioo 0 b, γ t ∈ A ∧ ψ (γ t) = t := by
  have hImage : DefinableSetOf S.Definable (ψ '' A) := S.definable_image hψ
  obtain ⟨l, b, hb, hAvoid⟩ :=
    exists_Ioo_disjoint_sdiff_singleton_of_finite (S.finiteFrontierReal hImage) 0
  have hDisjoint : Disjoint (Ioo 0 b) (frontier (ψ '' A)) := by
    apply disjoint_left.mpr
    intro t ht hFront
    exact disjoint_left.mp hAvoid ⟨hb.1.trans ht.1, ht.2⟩
      ⟨hFront, fun he => ht.1.ne' (mem_singleton_iff.mp he)⟩
  have hInterval : Ioo 0 b ⊆ ψ '' A := by
    apply (Ioo_subset_or_subset_compl_of_disjoint_frontier hDisjoint).resolve_right
    intro hOut
    obtain ⟨x, hx, hxψ⟩ := hSmall b hb.2
    exact hOut ⟨hPos x hx, hxψ⟩ (mem_image_of_mem ψ hx)
  let J := Ioo 0 b
  let X := J ×ˢ A
  have hJ : DefinableSetOf S.Definable J := S.definableIoo 0 b
  have hX : DefinableSetOf S.Definable X := S.definable_prod hJ hA
  have hFst : S.DefinableMap X Prod.fst := S.definable_restrict (subset_univ X) hX
    (S.definableMap_prod_fst ℝ (Rn n))
  have hSnd : S.DefinableMap X Prod.snd := S.definable_restrict (subset_univ X) hX
    (S.definableMap_prod_snd ℝ (Rn n))
  have hDef := S.definable_eq_of_definableMaps (S.definable_comp hSnd hψ (fun _ hz => hz.2)) hFst
  have hExists (t : ℝ) (ht : t ∈ J) : ∃ x : Rn n, (t, x) ∈ {p ∈ X | ψ p.2 = p.1} := by
    obtain ⟨x, hx, hEq⟩ := hInterval ht
    exact ⟨x, ⟨⟨ht, hx⟩, hEq⟩⟩
  obtain ⟨γ, hγ, hRel⟩ := S.definableChoiceOn hJ hDef hExists
  have hCoordinate (i : Fin n) : ∃ r ∈ Ioc 0 b, ContinuousOn (fun t => γ t i) (Ioo 0 r) := by
    obtain ⟨r, hr, hCont, _⟩ :=
      exists_initialContinuousMonotoneInterval hb.2 (S.definableMap_coordinate hγ i)
    exact ⟨r, hr, hCont⟩
  choose r hr hCont using hCoordinate
  have hNearJ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ J := Ioo_mem_nhdsGT hb.2
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ J ∧ ∀ i, t ∈ Ioo 0 (r i) :=
    hNearJ.and (eventually_all.mpr fun i => Ioo_mem_nhdsGT (hr i).1)
  obtain ⟨δ, hδ, hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  have hSmallSub : Ioo 0 δ ⊆ J := fun _ ht => (hSub ht).1
  exact ⟨δ, hδ, γ, S.definable_restrict hSmallSub (S.definableIoo 0 δ) hγ,
    continuousOn_pi.mpr fun i => (hCont i).mono fun _ ht => (hSub ht).2 i,
    fun t ht => ⟨(hRel t (hSmallSub ht)).1.2, (hRel t (hSmallSub ht)).2⟩⟩

/-- Coste Exercise 6.14. A definable function on a closed bounded
definable set has a uniform positive lower bound if it has positive
local lower bounds. The proof uses a definable choice curve and its
coordinatewise right limit. -/
theorem exists_pos_lowerBound_of_isClosed_isBounded (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {ψ : Rn n → ℝ} (hA : S.Definable A)
    (hClosed : IsClosed A) (hBound : Bornology.IsBounded A) (hψ : S.DefinableMap A ψ)
    (hLocal : ∀ x ∈ A, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[A] x, c ≤ ψ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ A, c ≤ ψ x := by
  by_contra hFail
  have hPos (x : Rn n) (hx : x ∈ A) : 0 < ψ x := by
    obtain ⟨c, hc, hNear⟩ := hLocal x hx
    have hAt : x ∈ {y | c ≤ ψ y} := mem_of_mem_nhdsWithin hx hNear
    exact hc.trans_le hAt
  have hSmall (c : ℝ) (hc : 0 < c) : ∃ x ∈ A, ψ x < c := by
    by_contra hNo
    apply hFail
    exact ⟨c, hc, fun x hx => le_of_not_gt fun h => hNo ⟨x, hx, h⟩⟩
  obtain ⟨b, hb, γ, hγ, _, hRel⟩ :=
    S.exists_definable_path_realizing_small_positive_values hA hψ hPos hSmall
  have hMap : MapsTo γ (Ioo 0 b) A := fun _ ht => (hRel _ ht).1
  obtain ⟨x, hLim⟩ := S.exists_rightLimit_of_bounded_definable_curve hb hγ
    (Bornology.IsBounded.subset hBound hMap.image_subset)
  have hJNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ A := hJNear.mono fun _ ht => hMap ht
  have hx : x ∈ A := hClosed.mem_of_tendsto hLim hNear
  have hLim' : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[A] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim, hNear⟩
  obtain ⟨c, hc, hLower⟩ := hLocal x hx
  have hcNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htJ, htC, htLo⟩ := (hJNear.and (hcNear.and (hLim'.eventually hLower))).exists
  exact (not_lt_of_ge htLo) ((hRel t htJ).2.trans_lt htC)

end LeanOMIN.OMinStructure
