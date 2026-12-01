import LeanOMIN.Chapter1.OrderedEndpoints
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial

/-!
# Intermediate values from finite interval decomposition

A continuous function on an interval takes an intermediate value if its
strict sublevel in the interval has finitely many interval and point pieces.
For polynomials the decomposition comes from the one-dimensional o-minimal
axiom, even over an ordered field with gaps.
-/

open Set Filter
open scoped Topology

namespace LeanOMIN

/-- The sublevel supremum argument for intermediate values works without
completeness of the underlying order. -/
theorem exists_eq_zero_of_continuous_of_finite_sublevel
    {F : Type*} [LinearOrder F] [DenselyOrdered F] [NoMaxOrder F]
    [TopologicalSpace F] [OrderTopology F] [Zero F]
    {f : F → F} (hf : Continuous f) {a b : F} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b)
    (hDecomp : IsFiniteUnionOfIntervalsAndPoints {x ∈ Icc a b | f x < 0}) :
    ∃ z ∈ Icc a b, f z = 0 := by
  let A : Set F := {x ∈ Icc a b | f x < 0}
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbA : b ∈ upperBounds A := fun _ h => h.1.2
  obtain ⟨z, hz⟩ := (hDecomp.exists_isLUB_or_unbounded ⟨a, haA⟩).resolve_right (by
    intro h
    exact h ⟨b, hbA⟩)
  have haz : a ≤ z := hz.1 haA
  have hzb : z ≤ b := hz.2 hbA
  have hzCl : z ∈ closure A := hz.mem_closure ⟨a, haA⟩
  have hzNonpos : f z ≤ 0 :=
    (closure_minimal (show A ⊆ f ⁻¹' Iic 0 from fun _ h => h.2.le)
      (isClosed_Iic.preimage hf)) hzCl
  refine ⟨z, ⟨haz, hzb⟩, le_antisymm hzNonpos ?_⟩
  by_contra hn
  have hNeg : f z < 0 := lt_of_not_ge hn
  have hlt : z < b := lt_of_le_of_ne hzb (fun he => hb.not_gt (he ▸ hNeg))
  letI : (𝓝[>] z).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hlt⟩
  have hNear : ∀ᶠ x in 𝓝 z, f x < 0 := hf.continuousAt.eventually (Iio_mem_nhds hNeg)
  have hIoo : ∀ᶠ x in 𝓝[>] z, x ∈ Ioo z b := Ioo_mem_nhdsGT hlt
  have hNegNear : ∀ᶠ x in 𝓝[>] z, f x < 0 := nhdsWithin_le_nhds hNear
  obtain ⟨x, hx, hfx⟩ := (hIoo.and hNegNear).exists
  exact hx.1.not_ge (hz.1 (show x ∈ A from ⟨⟨haz.trans hx.1.le, hx.2.le⟩, hfx⟩))

end LeanOMIN
