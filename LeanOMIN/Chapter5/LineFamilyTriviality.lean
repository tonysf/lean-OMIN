import LeanOMIN.Chapter2.OrderedCellDecomposition
import LeanOMIN.Chapter5.LineFiberCoordinates

/-!
# Triviality of definable families with line fibers

The base cells of an ordered decomposition admit a common increasing
coordinate change for a finite list of families. Restriction yields
Hardt trivializations on each base cell.
-/

open Set Function

namespace LeanOMIN

namespace LineFiberCoordinates

variable {S : OMinStructure} {m : ℕ} {A : Set (Rn m)}

/-- Restrict fiber coordinates to a trivialized subset. -/
def restrictHomeomorph (E : LineFiberCoordinates S A) {F : Set ℝ}
    {X : Set (Rn m × ℝ)}
    (hE : ∀ x ∈ A, ∀ t, (x, E.forward (x, t)) ∈ X ↔ t ∈ F) :
    (A ×ˢ F : Set (Rn m × ℝ)) ≃ₜ (lineCylinder A ∩ X : Set (Rn m × ℝ)) where
  toFun p := ⟨(p.val.1, E.forward p.val),
    ⟨⟨p.property.1, mem_univ _⟩, (hE p.val.1 p.property.1 p.val.2).mpr p.property.2⟩⟩
  invFun p := ⟨(p.val.1, E.inverse p.val), p.property.1.1,
    (hE p.val.1 p.property.1.1 _).mp (by simpa only [E.right_inv _ p.property.1.1] using p.property.2)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (E.left_inv p.val.1 p.property.1 p.val.2))
  right_inv p := Subtype.ext (Prod.ext rfl (E.right_inv p.val.1 p.property.1.1 p.val.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst.prodMk
      (E.continuous_forward.comp_continuous continuous_subtype_val
        (fun p => ⟨p.property.1, mem_univ _⟩))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst.prodMk
      (E.continuous_inverse.comp_continuous continuous_subtype_val (fun p => p.property.1))

theorem definableMap_forward_pair (E : LineFiberCoordinates S A) (hA : S.Definable A) :
    S.DefinableMap (lineCylinder A) (fun p => (p.1, E.forward p)) :=
  S.definableMap_prodMk
    (S.definable_restrict (subset_univ _) (definable_lineCylinder hA) (S.definableMap_prod_fst _ _))
    E.definable_forward

theorem definableMap_inverse_pair (E : LineFiberCoordinates S A) (hA : S.Definable A) :
    S.DefinableMap (lineCylinder A) (fun p => (p.1, E.inverse p)) :=
  S.definableMap_prodMk
    (S.definable_restrict (subset_univ _) (definable_lineCylinder hA) (S.definableMap_prod_fst _ _))
    E.definable_inverse

end LineFiberCoordinates

/-- Hardt triviality for definable families with one-dimensional ambient
fibers. The trivialization is an increasing coordinate change of each
entire line and is compatible with every listed family. -/
theorem OMinStructure.exists_lineFiberTrivialization (S : OMinStructure) {m : ℕ}
    (sets : List (Set (Rn m × ℝ))) (hSets : ∀ X ∈ sets, DefinableSetOf S.Definable X) :
    ∃ (B : CdcdOf S.Definable m)
      (E : ∀ b : {b // b ∈ B.cells}, LineFiberCoordinates S b.val.carrier),
      ∀ b X, X ∈ sets →
        ∃ F : Set ℝ, DefinableSetOf S.Definable F ∧
          ∀ x ∈ b.val.carrier, ∀ t, (x, (E b).forward (x, t)) ∈ X ↔ t ∈ F := by
  classical
  let encoded := sets.map (encodeSet (Rn m × ℝ))
  have hEncoded (Y : Set (Rn (m + 1))) (hY : Y ∈ encoded) : S.Definable Y := by
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact hSets X hX
  obtain ⟨D, B, k, f, U, hAdapt, hCells, hF, hC, hStrict⟩ :=
    S.exists_orderedStackDecomposition encoded hEncoded
  choose E hAlign using fun b : {b // b ∈ B.cells} =>
    LineFiberCoordinates.exists_aligning_cuts b.val.definable (f b) (hF b) (hC b) (hStrict b)
  refine ⟨B, E, ?_⟩
  intro b X hX
  obtain ⟨a, ha⟩ := b.val.isConnected.nonempty
  let F : Set ℝ := {t | (a, (E b).forward (a, t)) ∈ X}
  have hParam : S.DefinableMap (univ : Set ℝ) (fun t => (a, t)) :=
    S.definableMap_prodMk (S.definable_const univ a (S.definable_univ (n := 1))) (by
      simpa only [one_mul, add_zero] using S.definableRealAffine 1 0)
  have hFMap : S.DefinableMap (univ : Set ℝ) (fun t => (a, (E b).forward (a, t))) :=
    S.definable_comp (f := fun t => (a, t)) (g := fun p => (p.1, (E b).forward p))
      hParam ((E b).definableMap_forward_pair b.val.definable)
      (fun _ _ => ⟨ha, mem_univ _⟩)
  refine ⟨F, by simpa only [F, mem_univ, true_and] using S.definable_preimageOn hFMap (hSets X hX), ?_⟩
  intro x hx t
  let Y := encodeSet (Rn m × ℝ) X
  have hY : Y ∈ encoded := List.mem_map_of_mem hX
  let z (x : Rn m) := Fin.append x (scalarToRn1 ((E b).forward (x, t)))
  have hZ (u : Rn m) : z u ∈ Y ↔ (u, (E b).forward (u, t)) ∈ X := by
    change ((splitAtEquiv m 1 (z u)).1, rn1ToScalar (splitAtEquiv m 1 (z u)).2) ∈ X ↔ _
    simp [z]
  change (x, (E b).forward (x, t)) ∈ X ↔ (a, (E b).forward (a, t)) ∈ X
  rw [← hZ x, ← hZ a]
  have hSameCell (C : SplitCellOf S.Definable m 1) (hC : C ∈ (U b).cells)
      (hxC : z x ∈ C.core.carrier) (haC : z a ∈ C.core.carrier) :
      z x ∈ Y ↔ z a ∈ Y := by
    have hD : C ∈ D.cells := by
      rw [hCells]
      exact List.mem_flatMap.mpr ⟨b, by simp, hC⟩
    rcases hAdapt Y hY C.core (List.mem_map_of_mem hD) with hSub | hDis
    · exact ⟨fun _ => hSub haC, fun _ => hSub hxC⟩
    · exact ⟨fun h => (Set.disjoint_left.mp hDis hxC h).elim, fun h => (Set.disjoint_left.mp hDis haC h).elim⟩
  let c (i : Fin (k b)) : ℝ := i.val
  have hCStrict : StrictMono c := fun _ _ hij => Nat.cast_lt.mpr hij
  rcases mem_range_or_exists_mem_cutGap hCStrict t with ⟨i, rfl⟩ | ⟨j, hGap⟩
  · apply hSameCell ((U b).graph i) ((U b).mem_cells_iff.mpr (Or.inl ⟨i, rfl⟩))
    · exact ((U b).mem_graph i _ _).mpr ⟨hx, hAlign b i x hx⟩
    · exact ((U b).mem_graph i _ _).mpr ⟨ha, hAlign b i a ha⟩
  · have hGapMap (u : Rn m) (hu : u ∈ b.val.carrier) :
        (E b).forward (u, t) ∈ cutGap (fun i => f b i u) j := by
      constructor
      · intro i hi
        change f b i u < (E b).forward (u, t)
        rw [← hAlign b i u hu]
        exact (E b).strictMono_forward u hu (hGap.1 i hi)
      · intro i hi
        change (E b).forward (u, t) < f b i u
        rw [← hAlign b i u hu]
        exact (E b).strictMono_forward u hu (hGap.2 i hi)
    exact hSameCell ((U b).gap j) ((U b).mem_cells_iff.mpr (Or.inr ⟨j, rfl⟩))
      (((U b).mem_gap j _ _).mpr ⟨hx, hGapMap x hx⟩)
      (((U b).mem_gap j _ _).mpr ⟨ha, hGapMap a ha⟩)

end LeanOMIN
