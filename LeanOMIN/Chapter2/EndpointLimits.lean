import LeanOMIN.Chapter2.Subdivision
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

open Set Filter TopologicalSpace Topology Function

namespace LeanOMIN

/-! ### One-sided endpoint limits in the extended real line -/

/-- A strictly increasing real-valued map on an open interval has an extended-real limit at its
left endpoint from the right. -/
theorem exists_rightLimit_EReal_of_strictMonoOn_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L) := by
  let F : ℝ → EReal := fun x => f x
  have hmonoE : MonotoneOn F (Set.Ioo a b) :=
    (EReal.coe_strictMono.comp_strictMonoOn hmono).monotoneOn
  exact ⟨sInf (F '' Set.Ioo a b),
    hmonoE.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hab)
      (OrderBot.bddBelow _)⟩

/-- A strictly increasing real-valued map on an open interval has an extended-real limit at its
right endpoint from the left. -/
theorem exists_leftLimit_EReal_of_strictMonoOn_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  let F : ℝ → EReal := fun x => f x
  have hmonoE : MonotoneOn F (Set.Ioo a b) :=
    (EReal.coe_strictMono.comp_strictMonoOn hmono).monotoneOn
  exact ⟨sSup (F '' Set.Ioo a b),
    hmonoE.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.2 hab)
      (OrderTop.bddAbove _)⟩

/-- A strictly decreasing real-valued map on an open interval has an extended-real limit at its
left endpoint from the right. -/
theorem exists_rightLimit_EReal_of_strictAntiOn_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hanti : StrictAntiOn f (Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L) := by
  let F : ℝ → EReal := fun x => f x
  have hantiE : AntitoneOn F (Set.Ioo a b) :=
    (EReal.coe_strictMono.comp_strictAntiOn hanti).antitoneOn
  exact ⟨sSup (F '' Set.Ioo a b),
    hantiE.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hab)
      (OrderTop.bddAbove _)⟩

/-- A strictly decreasing real-valued map on an open interval has an extended-real limit at its
right endpoint from the left. -/
theorem exists_leftLimit_EReal_of_strictAntiOn_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hanti : StrictAntiOn f (Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  let F : ℝ → EReal := fun x => f x
  have hantiE : AntitoneOn F (Set.Ioo a b) :=
    (EReal.coe_strictMono.comp_strictAntiOn hanti).antitoneOn
  exact ⟨sInf (F '' Set.Ioo a b),
    hantiE.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.2 hab)
      (OrderBot.bddBelow _)⟩

/-- A real-valued map with subsingleton image on a nonempty open interval has an extended-real
limit at its left endpoint from the right. -/
theorem exists_rightLimit_EReal_of_subsingleton_image_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hconst : Set.Subsingleton (f '' Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L) := by
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hab
  refine ⟨f x, ?_⟩
  apply Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  exact_mod_cast hconst ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- A real-valued map with subsingleton image on a nonempty open interval has an extended-real
limit at its right endpoint from the left. -/
theorem exists_leftLimit_EReal_of_subsingleton_image_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hconst : Set.Subsingleton (f '' Set.Ioo a b)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hab
  refine ⟨f x, ?_⟩
  apply Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsLT hab] with y hy
  exact_mod_cast hconst ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

namespace RealSubdivision

/-- The first gap of a three-behavior subdivision gives an extended-real limit at the left
endpoint from the right. -/
theorem exists_limitAt_leftEndpoint_EReal
    {f : ℝ → ℝ} {a b : ℝ} (D : RealSubdivision a b)
    (hbehavior : ∀ i : Fin (D.n + 1),
      StrictMonoOn f (D.gap i) ∨
        StrictAntiOn f (D.gap i) ∨
        Set.Subsingleton (f '' D.gap i)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L) := by
  let i : Fin (D.n + 1) := 0
  let c : ℝ := D.point i.succ
  have hgap : D.gap i = Set.Ioo a c := by
    simp [i, c, RealSubdivision.gap, D.point_zero]
  have hac : a < c := Set.nonempty_Ioo.mp (hgap ▸ D.gap_nonempty i)
  rcases hbehavior i with hmono | hanti | hconst
  · rw [hgap] at hmono
    exact exists_rightLimit_EReal_of_strictMonoOn_Ioo hac hmono
  · rw [hgap] at hanti
    exact exists_rightLimit_EReal_of_strictAntiOn_Ioo hac hanti
  · rw [hgap] at hconst
    exact exists_rightLimit_EReal_of_subsingleton_image_Ioo hac hconst

/-- The last gap of a three-behavior subdivision gives an extended-real limit at the right
endpoint from the left.  This also covers the subdivision with no interior breakpoints. -/
theorem exists_limitAt_rightEndpoint_EReal
    {f : ℝ → ℝ} {a b : ℝ} (D : RealSubdivision a b)
    (hbehavior : ∀ i : Fin (D.n + 1),
      StrictMonoOn f (D.gap i) ∨
        StrictAntiOn f (D.gap i) ∨
        Set.Subsingleton (f '' D.gap i)) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  let i : Fin (D.n + 1) := Fin.last D.n
  let c : ℝ := D.point i.castSucc
  have hgap : D.gap i = Set.Ioo c b := by
    simp [i, c, RealSubdivision.gap, D.point_last]
  have hcb : c < b := Set.nonempty_Ioo.mp (hgap ▸ D.gap_nonempty i)
  rcases hbehavior i with hmono | hanti | hconst
  · rw [hgap] at hmono
    exact exists_leftLimit_EReal_of_strictMonoOn_Ioo hcb hmono
  · rw [hgap] at hanti
    exact exists_leftLimit_EReal_of_strictAntiOn_Ioo hcb hanti
  · rw [hgap] at hconst
    exact exists_leftLimit_EReal_of_subsingleton_image_Ioo hcb hconst

end RealSubdivision

end LeanOMIN
