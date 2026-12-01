import LeanOMIN.Chapter4.ParameterizedShear
import LeanOMIN.Chapter5.GenericFiberClosure
import LeanOMIN.Chapter5.GenericFiniteFibers

/-!
# Finite-fiber frontier arrangements over the germ field

The polynomial shear in Coste's triangulation proof can be chosen in the
original real field from a definable family, then applied in the generic
fiber. The fiberwise frontier operation and finiteness both transfer.
-/

open Set Filter Function

namespace LeanOMIN

/-- The union of the fiberwise frontiers of a finite arrangement. -/
def fiberwiseFrontierUnion {m d : ℕ} : List (Set (Rn (m + d))) → Set (Rn (m + d))
  | [] => ∅
  | A :: sets => fiberwiseFrontier (m := m) (n := d) A ∪ fiberwiseFrontierUnion sets

theorem coordinateFiber_fiberwiseFrontierUnion {m d : ℕ} (sets : List (Set (Rn (m + d)))) (t : Rn m) :
    coordinateFiber t (fiberwiseFrontierUnion sets) =
      ambientFrontierUnion (sets.map (coordinateFiber t)) := by
  induction sets with
  | nil => rfl
  | cons A sets ih =>
      change coordinateFiber t (fiberwiseFrontier A) ∪ coordinateFiber t (fiberwiseFrontierUnion sets) = _
      rw [coordinateFiber_fiberwiseFrontier, ih]
      rfl

theorem OMinStructure.definableFiberwiseFrontierUnion (S : OMinStructure)
    {m d : ℕ} (sets : List (Set (Rn (m + d)))) (hSets : ∀ A ∈ sets, S.Definable A) :
    S.Definable (fiberwiseFrontierUnion sets) := by
  induction sets with
  | nil => exact S.definable_empty
  | cons A sets ih =>
      exact S.definable_union (S.definableFiberwiseFrontier (hSets A List.mem_cons_self))
        (ih fun B hB => hSets B (List.mem_cons_of_mem _ hB))

theorem image_fiberwiseFrontierUnion_fiberwiseHomeomorph {m d : ℕ} (e : Rn d ≃ₜ Rn d)
    (sets : List (Set (Rn (m + d)))) : fiberwiseHomeomorph m e '' fiberwiseFrontierUnion sets =
      fiberwiseFrontierUnion (sets.map fun A => fiberwiseHomeomorph m e '' A) := by
  induction sets with
  | nil => exact image_empty _
  | cons A sets ih =>
      simp only [fiberwiseFrontierUnion, List.map_cons, image_union,
        image_fiberwiseFrontier_fiberwiseHomeomorph, ih]

theorem OMinStructure.dim_coordinateFiber_fiberwiseFrontierUnion_lt (S : OMinStructure)
    [DefinableRealField S] {m d : ℕ} (sets : List (Set (Rn (m + d)))) (hSets : ∀ A ∈ sets, S.Definable A)
    (t : Rn m) : S.dim (coordinateFiber t (fiberwiseFrontierUnion sets)) < (d : WithBot ℕ) := by
  induction sets with
  | nil =>
      have he : coordinateFiber t (fiberwiseFrontierUnion ([] : List (Set (Rn (m + d))))) = ∅ := rfl
      rw [he, S.dim_empty]
      exact WithBot.bot_lt_coe d
  | cons A sets ih =>
      have hA := S.definableCoordinateFiber (hSets A List.mem_cons_self) t
      have hS : ∀ B ∈ sets, S.Definable B := fun B hB => hSets B (List.mem_cons_of_mem _ hB)
      change S.dim (coordinateFiber t (fiberwiseFrontier A) ∪ coordinateFiber t (fiberwiseFrontierUnion sets)) < _
      rw [coordinateFiber_fiberwiseFrontier, S.dim_union (S.definableFrontier hA)
        (S.definableCoordinateFiber (S.definableFiberwiseFrontierUnion sets hS) t)]
      exact max_lt (S.dim_frontier_lt_ambient hA) (ih hS)

namespace DefinableGerm

open scoped LeanOMIN.DefinableGerm

variable {S : OMinStructure} [DefinableRealField S] {m d : ℕ} {l : Filter (Rn m)}
  [DecidesDefinable S l]

/-- The generic fiber of a fiberwise frontier is the frontier in the germ order topology. -/
theorem genericFiber_fiberwiseFrontier {A : Set (Rn (m + d))} (hA : S.Definable A) :
    genericFiber S l (coordinateFamily (fiberwiseFrontier A)) = frontier (genericFiber S l (coordinateFamily A)) := by
  rw [fiberwiseFrontier, coordinateFamily_inter, genericFiber_inter,
    genericFiber_fiberwiseClosure hA, genericFiber_fiberwiseClosure (S.definable_compl hA)]
  have he : coordinateFamily Aᶜ = (coordinateFamily A)ᶜ := rfl
  rw [he, genericFiber_compl (definable_coordinateFamily hA), frontier_eq_closure_inter_closure]

/-- A finite family arrangement and its union of frontiers commute with passing to generic fibers. -/
theorem genericFiber_fiberwiseFrontierUnion (sets : List (Set (Rn (m + d))))
    (hSets : ∀ A ∈ sets, S.Definable A) :
    genericFiber S l (coordinateFamily (fiberwiseFrontierUnion sets)) =
      ambientFrontierUnion (sets.map fun A => genericFiber S l (coordinateFamily A)) := by
  induction sets with
  | nil =>
      change genericFiber S l (∅ : Set (Rn m × Rn d)) = ∅
      ext x
      obtain ⟨f, hf, rfl⟩ := exists_vectorRep x
      haveI : l.NeBot := DecidesDefinable.neBot (S := S)
      rw [vectorOfFun_mem_genericFiber_iff]
      simpa using Filter.neBot_iff.mp (DecidesDefinable.neBot (S := S) (l := l))
  | cons A sets ih =>
      have hA := hSets A List.mem_cons_self
      have hS : ∀ B ∈ sets, S.Definable B := fun B hB => hSets B (List.mem_cons_of_mem _ hB)
      change genericFiber S l (coordinateFamily (fiberwiseFrontier A) ∪
        coordinateFamily (fiberwiseFrontierUnion sets)) =
          frontier (genericFiber S l (coordinateFamily A)) ∪
            ambientFrontierUnion (sets.map fun A => genericFiber S l (coordinateFamily A))
      rw [genericFiber_union (definable_coordinateFamily (S.definableFiberwiseFrontier hA))
        (definable_coordinateFamily (S.definableFiberwiseFrontierUnion sets hS)),
        genericFiber_fiberwiseFrontier hA, ih hS]

end DefinableGerm

open scoped LeanOMIN.DefinableGerm

/-- A real polynomial shear makes the ambient frontier arrangement of the
generic fibers finite along every vertical line, for arbitrary parameter dimension. -/
theorem OMinStructure.exists_parameterPolynomialShear_finite_genericFrontiers (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} (p : DefinableType S m)
    (sets : List (Set (Rn (m + (n + 1))))) (hSets : ∀ A ∈ sets, S.Definable A) :
    ∃ q : Fin n → Polynomial ℝ, (∀ i, (q i).natDegree ≤ m + n) ∧
      let e := parameterPolynomialShear m q
      let F := e '' fiberwiseFrontierUnion sets
      S.Definable F ∧
        p.fiber (coordinateFamily F) =
          ambientFrontierUnion (sets.map fun A => p.fiber (coordinateFamily (e '' A))) ∧
        ∀ u : Fin n → p.GermField, (DefinableGerm.genericVerticalFiber (coordinateFamily F) u).Finite := by
  let G := fiberwiseFrontierUnion sets
  have hG : S.Definable G := S.definableFiberwiseFrontierUnion sets hSets
  obtain ⟨q, hDeg, hFinite⟩ := S.exists_polynomialShear_finite_coordinateFibers hG
    (S.dim_coordinateFiber_fiberwiseFrontierUnion_lt sets hSets)
  let e := parameterPolynomialShear m q
  let F := e '' G
  have he := S.definableMap_parameterPolynomialShear m q
  have hImage {A : Set (Rn (m + (n + 1)))} (hA : S.Definable A) : S.Definable (e '' A) :=
    S.definable_image (S.definable_restrict (B := A) (subset_univ A) hA he)
  have hF : S.Definable F := hImage hG
  refine ⟨q, hDeg, hF, ?_, ?_⟩
  · have hSets' : ∀ A ∈ sets.map (fun B => e '' B), S.Definable A := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact hImage (hSets B hB)
    have hTransport : F = fiberwiseFrontierUnion (sets.map fun B => e '' B) :=
      image_fiberwiseFrontierUnion_fiberwiseHomeomorph (polynomialShearHomeomorph q) sets
    change DefinableGerm.genericFiber S p.toFilter (coordinateFamily F) = _
    rw [hTransport, DefinableGerm.genericFiber_fiberwiseFrontierUnion _ hSets', List.map_map]
    rfl
  · intro u
    apply DefinableGerm.genericVerticalFiber_finite (definable_coordinateFamily hF) _ u
    intro t x
    have hFiber : coordinateFiber t F = polynomialShear q '' coordinateFiber t G :=
      coordinateFiber_image_fiberwiseHomeomorph (polynomialShearHomeomorph q) t G
    have hFin : (coordinateFiber x (coordinateFiber t F)).Finite := hFiber.symm ▸ hFinite t x
    have hInj : Injective scalarToRn1 :=
      (show LeftInverse rn1ToScalar scalarToRn1 from rn1ToScalar_scalarToRn1).injective
    exact (hFin.preimage hInj.injOn).to_subtype

end LeanOMIN
