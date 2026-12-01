import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Chapter3.DimensionValue

open Set

namespace LeanOMIN

@[simp] theorem coordinateFiber_nonempty_iff {m n : ℕ} {a : Rn m}
    {A : Set (Rn (m + n))} : (coordinateFiber a A).Nonempty ↔ a ∈ prefixProjection m n A :=
  Iff.rfl

private theorem carrier_eq_or_disjoint {Def : ∀ {m : ℕ}, Set (Rn m) → Prop}
    {m : ℕ} {D : CdcdOf Def m} {b c : CellOf Def m} (hb : b ∈ D.cells) (hc : c ∈ D.cells) :
    b.carrier = c.carrier ∨ Disjoint b.carrier c.carrier := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inr (D.disjoint.rel_get_of_lt hij)
  · exact Or.inl rfl
  · exact Or.inr (D.disjoint.rel_get_of_lt hji).symm

/-- Over a common prefix cell, each top cell has nonempty fibers everywhere or empty fibers everywhere. -/
theorem CdcdOf.HasSharedPrefixes.exists_prefixDecomposition_with_constantFiberSupport
    {Def : ∀ {m : ℕ}, Set (Rn m) → Prop} {m n : ℕ}
    {D : CdcdOf Def (m + n)} (h : D.HasSharedPrefixes) :
    ∃ B : CdcdOf Def m, B.HasSharedPrefixes ∧
      ∀ b ∈ B.cells, ∀ c ∈ D.cells,
        (∀ a ∈ b.carrier, (coordinateFiber a c.carrier).Nonempty) ∨
          (∀ a ∈ b.carrier, coordinateFiber a c.carrier = ∅) := by
  obtain ⟨B, hB, hProj, _⟩ := h.exists_prefixDecomposition
  refine ⟨B, hB, ?_⟩
  intro b hb c hc
  obtain ⟨b', hb', hProjEq⟩ := hProj c hc
  rcases carrier_eq_or_disjoint hb hb' with heq | hDisjoint
  · refine Or.inl fun a ha => coordinateFiber_nonempty_iff.mpr ?_
    rwa [hProjEq, ← heq]
  · refine Or.inr fun a ha => not_nonempty_iff_eq_empty.mp ?_
    intro hFiber
    exact disjoint_left.mp hDisjoint ha (hProjEq ▸ coordinateFiber_nonempty_iff.mp hFiber)

/-- For a nonempty fiber of a cylindrical cell, the numerical dimensions of the
prefix and the fiber are natural numbers adding to the dimension of the cell. -/
theorem IsCylindricalCell.exists_coordinateFiber_dim {S : OMinStructure} [DefinableRealField S]
    {m n : ℕ} {C : CellOf S.Definable (m + n)} (hC : IsCylindricalCell S C)
    {a : Rn m} (ha : (coordinateFiber a C.carrier).Nonempty) :
    ∃ p k : ℕ, S.dim (prefixProjection m n C.carrier) = p ∧
      S.dim (coordinateFiber a C.carrier) = k ∧ p + k = C.shape.dim := by
  obtain ⟨F, hF, hFCell, P, hP, hPCell, hDim⟩ := hC.exists_coordinateFiberCell_with_dimension a ha
  exact ⟨P.shape.dim, F.shape.dim, hP ▸ hPCell.dim_eq, hF ▸ hFCell.dim_eq, hDim⟩

/-- All nonempty fibers of an individual recursive cylindrical cell have the same dimension. -/
theorem IsCylindricalCell.dim_coordinateFiber_eq_of_nonempty {S : OMinStructure} [DefinableRealField S]
    {m n : ℕ} {C : CellOf S.Definable (m + n)} (hC : IsCylindricalCell S C)
    {a b : Rn m} (ha : (coordinateFiber a C.carrier).Nonempty)
    (hb : (coordinateFiber b C.carrier).Nonempty) :
    S.dim (coordinateFiber a C.carrier) = S.dim (coordinateFiber b C.carrier) := by
  obtain ⟨p, k, hp, hk, hpk⟩ := hC.exists_coordinateFiber_dim ha
  obtain ⟨q, l, hq, hl, hql⟩ := hC.exists_coordinateFiber_dim hb
  have hpq : p = q := WithBot.coe_injective (hp.symm.trans hq)
  have hkl : k = l := by omega
  rw [hk, hl, hkl]

/-- The numerical dimension of the fiber of each top cell is constant over each
cell of the common prefix decomposition. Empty fibers have dimension `⊥`. -/
theorem CdcdOf.HasSharedPrefixes.exists_prefixDecomposition_with_constantFiberDim
    {S : OMinStructure} [DefinableRealField S] {m n : ℕ} {D : CdcdOf S.Definable (m + n)}
    (h : D.HasSharedPrefixes) (hCells : ∀ c ∈ D.cells, IsCylindricalCell S c) :
    ∃ B : CdcdOf S.Definable m, B.HasSharedPrefixes ∧
      ∀ b ∈ B.cells, ∀ c ∈ D.cells, ∃ d : WithBot ℕ,
        ∀ a ∈ b.carrier, S.dim (coordinateFiber a c.carrier) = d := by
  obtain ⟨B, hB, hSupport⟩ := h.exists_prefixDecomposition_with_constantFiberSupport
  refine ⟨B, hB, ?_⟩
  intro b hb c hc
  rcases hSupport b hb c hc with hNonempty | hEmpty
  · obtain ⟨a, ha⟩ := b.isConnected.1
    refine ⟨S.dim (coordinateFiber a c.carrier), fun y hy => ?_⟩
    exact (hCells c hc).dim_coordinateFiber_eq_of_nonempty (hNonempty y hy) (hNonempty a ha)
  · exact ⟨⊥, fun a ha => OMinStructure.dim_eq_bot_iff.mpr (hEmpty a ha)⟩

end LeanOMIN
