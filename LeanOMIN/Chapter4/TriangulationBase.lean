import LeanOMIN.Chapter4.LineTriangulation
import LeanOMIN.Chapter4.ShearedFrontiers

open Set

namespace LeanOMIN

/-- Coste 4.4 in a fixed ambient dimension. -/
def OMinStructure.HasDefinableTriangulation (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ ⦃A : Set (Rn n)⦄, S.Definable A → IsCompact A →
    ∀ sets : List (Set (Rn n)), (∀ B ∈ sets, S.Definable B ∧ B ⊆ A) →
      Nonempty (DefinableTriangulation S A sets)

theorem OMinStructure.hasDefinableTriangulation_zero (S : OMinStructure) :
    S.HasDefinableTriangulation 0 := by
  intro A _ _ sets hSets
  exact S.exists_definableTriangulation_zero sets (fun B hB => (hSets B hB).2)

theorem OMinStructure.hasDefinableTriangulation_one (S : OMinStructure) :
    S.HasDefinableTriangulation 1 := by
  intro A hA hCompact sets hSets
  exact S.exists_definableTriangulation_one hA hCompact.isClosed hCompact.isBounded sets
    (fun B hB => (hSets B hB).1) (fun B hB => (hSets B hB).2)

private theorem prefixProjection_eq_image {m n : ℕ} (F : Set (Rn (m + n))) :
    prefixProjection m n F = (fun z => (splitAtEquiv m n z).1) '' F := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Fin.append x y, hy, by simp only [splitAtEquiv_fin_append]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(splitAtEquiv m n z).2, by
      rw [← splitAtEquiv_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]
      exact hz⟩

/-- Projecting a compact Euclidean set to an initial block preserves compactness. -/
theorem isCompact_prefixProjection {m n : ℕ} {F : Set (Rn (m + n))} (hF : IsCompact F) :
    IsCompact (prefixProjection m n F) := by
  rw [prefixProjection_eq_image]
  apply hF.image
  refine continuous_pi fun i => ?_
  have h (z : Rn (m + n)) : (splitAtEquiv m n z).1 i = z (Fin.castAdd n i) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
    rw [splitAtEquiv_symm_apply, splitAtEquiv_fin_append, Fin.append_left]
  simpa only [h] using (continuous_apply (Fin.castAdd n i) :
    Continuous (fun z : Rn (m + n) => z (Fin.castAdd n i)))

namespace FrontierStackDecomposition

variable {S : OMinStructure} {m : ℕ} {F : Set (Rn (m + 1))}
  {sets : List (Set (Rn (m + 1)))} (D : FrontierStackDecomposition S F sets)

/-- A base cell is supported by the frontier exactly when its stack has a cut. -/
theorem mem_prefixProjection_iff (b : {b // b ∈ D.base.cells}) {x : Rn m}
    (hx : x ∈ b.val.carrier) : x ∈ prefixProjection m 1 F ↔ 0 < D.size b := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← scalarToRn1_rn1ToScalar y] at hy
    obtain ⟨i, _⟩ := (D.frontier_mem b x hx _).mp hy
    exact Nat.zero_lt_of_lt i.isLt
  · intro hn
    let i : Fin (D.size b) := ⟨0, hn⟩
    exact ⟨scalarToRn1 (D.cut b i x), (D.frontier_mem b x hx _).mpr ⟨i, rfl⟩⟩

/-- Base cells lying over the support of the frontier. -/
def supportedBaseCarriers : List (Set (Rn m)) :=
  (D.base.cells.attach.filter (fun b => decide (0 < D.size b))).map (fun b => b.val.carrier)

theorem mem_supportedBaseCarriers {U : Set (Rn m)} :
    U ∈ D.supportedBaseCarriers ↔ ∃ b : {b // b ∈ D.base.cells}, 0 < D.size b ∧ b.val.carrier = U := by
  simp only [supportedBaseCarriers, List.mem_map, List.mem_filter, List.mem_attach, true_and,
    decide_eq_true_eq]

theorem supportedBaseCarriers_definable_subset {U : Set (Rn m)} (hU : U ∈ D.supportedBaseCarriers) :
    S.Definable U ∧ U ⊆ prefixProjection m 1 F := by
  obtain ⟨b, hb, rfl⟩ := D.mem_supportedBaseCarriers.mp hU
  exact ⟨b.val.definable, fun _ hx => (D.mem_prefixProjection_iff b hx).mpr hb⟩

theorem exists_supportedBaseCarrier {x : Rn m} (hx : x ∈ prefixProjection m 1 F) :
    ∃ U ∈ D.supportedBaseCarriers, x ∈ U := by
  obtain ⟨b, hb, hxB⟩ := D.base.cover x
  let c : {b // b ∈ D.base.cells} := ⟨b, hb⟩
  exact ⟨b.carrier, D.mem_supportedBaseCarriers.mpr ⟨c, (D.mem_prefixProjection_iff c hxB).mp hx, rfl⟩,
    hxB⟩

/-- The induction hypothesis triangulates the projected set compatibly with
the base cells of the frontier stack. -/
theorem exists_baseTriangulation (hInd : S.HasDefinableTriangulation m)
    (hF : S.Definable F) (hCompact : IsCompact F) :
    Nonempty (DefinableTriangulation S (prefixProjection m 1 F) D.supportedBaseCarriers) :=
  hInd (S.definable_projection hF) (isCompact_prefixProjection hCompact)
    D.supportedBaseCarriers (fun _ hU => D.supportedBaseCarriers_definable_subset hU)

end FrontierStackDecomposition

/-- Apply the lower-dimensional triangulation theorem to the base of the
sheared frontier arrangement. -/
theorem OMinStructure.exists_shearedBaseTriangulation (S : OMinStructure) {m : ℕ}
    (hInd : S.HasDefinableTriangulation m) {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (hCompact : IsCompact A)
    (sets : List (Set (Rn (m + 1)))) (hSets : ∀ B ∈ sets, S.Definable B ∧ B ⊆ A) :
    ∃ p : Fin m → Polynomial ℝ, (∀ i, (p i).natDegree ≤ m) ∧
      let targets := (A :: sets).map (fun B => polynomialShear p '' B)
      let F := ambientFrontierUnion targets
      IsCompact F ∧ (∀ x, (coordinateFiber x F).Finite) ∧
      prefixProjection m 1 F = prefixProjection m 1 (polynomialShear p '' A) ∧
      ∃ D : FrontierStackDecomposition S F targets,
        Nonempty (DefinableTriangulation S (prefixProjection m 1 F) D.supportedBaseCarriers) := by
  obtain ⟨p, hp, hF, hFCompact, hFinite, hProj, ⟨D⟩⟩ :=
    S.exists_shearedFrontierStackDecomposition_of_subsets hA hCompact sets hSets
  exact ⟨p, hp, hFCompact, hFinite, hProj, D, D.exists_baseTriangulation hInd hF hFCompact⟩

end LeanOMIN
