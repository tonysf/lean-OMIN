import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Real
import Mathlib.Topology.UniformSpace.Real

open Set Filter Topology

namespace LeanOMIN

/-- Continuity of the horizontal and vertical slices is joint continuity
when each vertical slice is monotone or antitone. -/
theorem continuousOn_of_continuous_monotone_slices
    {X : Type*} [TopologicalSpace X] {U : Set X} {a b : ℝ} {f : X × ℝ → ℝ}
    (hHorizontal : ∀ t ∈ Ioo a b, ContinuousOn (fun x => f (x, t)) U)
    (hVertical : ∀ x ∈ U, ContinuousOn (fun t => f (x, t)) (Ioo a b))
    (hOrder : ∀ x ∈ U, MonotoneOn (fun t => f (x, t)) (Ioo a b) ∨
      AntitoneOn (fun t => f (x, t)) (Ioo a b)) :
    ContinuousOn f (U ×ˢ Ioo a b) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  change Tendsto f (𝓝[U ×ˢ Ioo a b] (x, t)) (𝓝 (f (x, t)))
  rw [(nhds_basis_Ioo (f (x, t))).tendsto_right_iff]
  rintro ⟨l, r⟩ hlr
  let J := Ioo l r
  have hJ : J ∈ 𝓝 (f (x, t)) := Ioo_mem_nhds hlr.1 hlr.2
  have hVertAt := (hVertical x hx t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hNear : Ioo a b ∩ (fun s => f (x, s)) ⁻¹' J ∈ 𝓝 t :=
    inter_mem (isOpen_Ioo.mem_nhds ht) (hVertAt.preimage_mem_nhds hJ)
  obtain ⟨⟨u, v⟩, huv, hsmall⟩ := (nhds_basis_Ioo t).mem_iff.mp hNear
  obtain ⟨s₁, hu₁, h₁t⟩ := exists_between huv.1
  obtain ⟨s₂, ht₂, h₂v⟩ := exists_between huv.2
  have hs₁ : s₁ ∈ Ioo a b ∧ f (x, s₁) ∈ J := hsmall ⟨hu₁, h₁t.trans huv.2⟩
  have hs₂ : s₂ ∈ Ioo a b ∧ f (x, s₂) ∈ J := hsmall ⟨huv.1.trans ht₂, h₂v⟩
  let W := (U ∩ (fun y => f (y, s₁)) ⁻¹' J) ∩ (fun y => f (y, s₂)) ⁻¹' J
  have h₁ : (fun y => f (y, s₁)) ⁻¹' J ∈ 𝓝[U] x :=
    hHorizontal s₁ hs₁.1 x hx (Ioo_mem_nhds hs₁.2.1 hs₁.2.2)
  have h₂ : (fun y => f (y, s₂)) ⁻¹' J ∈ 𝓝[U] x :=
    hHorizontal s₂ hs₂.1 x hx (Ioo_mem_nhds hs₂.2.1 hs₂.2.2)
  have hW : W ∈ 𝓝[U] x := inter_mem (inter_mem self_mem_nhdsWithin h₁) h₂
  change f ⁻¹' J ∈ 𝓝[U ×ˢ Ioo a b] (x, t)
  refine mem_nhdsWithin_prod_iff.mpr
    ⟨W, hW, Ioo s₁ s₂, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h₁t ht₂), ?_⟩
  rintro ⟨y, s⟩ ⟨hy, hs⟩
  have hs' : s ∈ Ioo a b := ⟨hs₁.1.1.trans hs.1, hs.2.trans hs₂.1.2⟩
  have hy₁ : f (y, s₁) ∈ J := hy.1.2
  have hy₂ : f (y, s₂) ∈ J := hy.2
  rcases hOrder y hy.1.1 with hmono | hanti
  · exact ⟨hy₁.1.trans_le (hmono hs₁.1 hs' hs.1.le), (hmono hs' hs₂.1 hs.2.le).trans_lt hy₂.2⟩
  · exact ⟨hy₂.1.trans_le (hanti hs' hs₂.1 hs.2.le), (hanti hs₁.1 hs' hs.1.le).trans_lt hy₁.2⟩

end LeanOMIN
