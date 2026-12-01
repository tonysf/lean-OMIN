import LeanOMIN.Chapter4.PiecewiseAffineFibers

open Set Function Geometry Topology

namespace LeanOMIN

/-- The unit square used in Coste's counterexample. -/
def unitSquare : Set (Rn 2) := {z | ∀ i, z i ∈ Icc (0 : ℝ) 1}

/-- The polynomial map taking `(x,y)` to `(x,xy)`. -/
def multiplicationMap (z : Rn 2) : Rn 2 := ![z 0, z 0 * z 1]

def multiplicationMapToRange (z : unitSquare) : multiplicationMap '' unitSquare :=
  ⟨multiplicationMap z.val, mem_image_of_mem _ z.property⟩

theorem isCompact_unitSquare : IsCompact unitSquare := by
  have he : unitSquare = Set.pi (univ : Set (Fin 2)) (fun _ => Icc (0 : ℝ) 1) := by
    ext z
    change (∀ i, z i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin 2)), z i ∈ Icc (0 : ℝ) 1
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem OMinStructure.definable_unitSquare (S : OMinStructure) : S.Definable unitSquare := by
  have hI (i : Fin 2) : S.Definable {z : Rn 2 | z i ∈ Icc (0 : ℝ) 1} := by
    simpa only [mem_univ, true_and] using
      S.definable_preimageOn (S.definableCoordinateEval i) (S.definableIcc 0 1)
  convert S.definable_inter (hI 0) (hI 1) using 1
  ext z
  change (∀ i, z i ∈ Icc (0 : ℝ) 1) ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1
  refine ⟨fun h => ⟨h 0, h 1⟩, ?_⟩
  intro h i
  fin_cases i
  · exact h.1
  · exact h.2

theorem continuous_multiplicationMap : Continuous multiplicationMap := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 0).mul (continuous_apply 1)

theorem OMinStructure.definable_multiplicationMap (S : OMinStructure) :
    S.DefinableMap (univ : Set (Rn 2)) multiplicationMap := by
  apply S.definableMap_of_coordinateRn
    (show DefinableSetOf S.Definable (univ : Set (Rn 2)) from S.definable_univ)
  intro i
  fin_cases i
  · exact S.definableCoordinateEval 0
  · exact OMinStructure.definableMap_mul (S.definableCoordinateEval 0) (S.definableCoordinateEval 1)

private theorem eq_of_multiplicationMap_eq {x y : Rn 2} (hx : x 0 ≠ 0)
    (he : multiplicationMap x = multiplicationMap y) : x = y := by
  have h₀ := congrArg (fun z : Rn 2 => z 0) he
  have h₁ := congrArg (fun z : Rn 2 => z 1) he
  change x 0 = y 0 at h₀
  change x 0 * x 1 = y 0 * y 1 at h₁
  rw [← h₀] at h₁
  funext i
  fin_cases i
  · exact h₀
  · exact mul_left_cancel₀ hx h₁

private theorem multiplicationMap_eq_zero_of_first_eq_zero {x : Rn 2} (hx : x 0 = 0) :
    multiplicationMap x = 0 := by
  funext i
  fin_cases i <;> simp [multiplicationMap, hx]

private def squarePoint (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : unitSquare :=
  ⟨![x, y], fun i => by fin_cases i <;> assumption⟩

private def rightSquare : Set unitSquare := {z | 0 < z.val 0}

private def leftEdgePoint (t : Icc (0 : ℝ) 1) : unitSquare :=
  squarePoint 0 t.val ⟨le_rfl, zero_le_one⟩ t.property

private theorem leftEdgePoint_mem_closure_rightSquare (t : Icc (0 : ℝ) 1) :
    leftEdgePoint t ∈ closure rightSquare := by
  let E := {z ∈ unitSquare | 0 < z 0}
  have he : (Subtype.val : unitSquare → Rn 2) '' rightSquare = E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hxPositive⟩
      exact ⟨⟨x, hx⟩, hxPositive, rfl⟩
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image rightSquare, he]
  let p (r : ℝ) : Rn 2 := ![r, t.val]
  have hp : Continuous p := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  have hMap : MapsTo p (Ioc (0 : ℝ) 1) E := fun r hr =>
    ⟨(squarePoint r t.val ⟨hr.1.le, hr.2⟩ t.property).property, hr.1⟩
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact hMap.closure hp h0

/-- The multiplication map on the unit square cannot become affine on each
face of a finite simplicial complex after changing the source by a
homeomorphism and injecting the target into a Euclidean space. -/
theorem multiplicationMap_not_piecewiseAffine {m n : ℕ}
    (K : SimplicialComplex ℝ (Rn m)) (hK : K.faces.Finite) (T : K.space ≃ₜ unitSquare)
    (j : (multiplicationMap '' unitSquare : Set (Rn 2)) → Rn n) (hj : Injective j)
    (g : Rn m → Rn n) (hConj : ∀ z : K.space, g z.val = j (multiplicationMapToRange (T z))) :
    ¬ ∀ s : SimplexFace K, ∃ A : Rn m →ᵃ[ℝ] Rn n, EqOn g A s.hull := by
  intro hAffine
  let Y := (j ∘ multiplicationMapToRange) '' rightSquare
  let D := {z ∈ K.space | g z ∈ Y}
  have hY (y : Rn n) (hy : y ∈ Y) : {z ∈ K.space | g z = y}.Finite := by
    obtain ⟨w, hw, rfl⟩ := hy
    apply Set.Subsingleton.finite
    have hUniq (x : Rn m) (hx : x ∈ {z ∈ K.space | g z = (j ∘ multiplicationMapToRange) w}) :
        T ⟨x, hx.1⟩ = w := by
      apply Subtype.ext
      have he := hj ((hConj ⟨x, hx.1⟩).symm.trans hx.2)
      have he' : multiplicationMap (T ⟨x, hx.1⟩).val = multiplicationMap w.val := congrArg Subtype.val he
      have hw0 : w.val 0 ≠ 0 := (show 0 < w.val 0 from hw).ne'
      exact (eq_of_multiplicationMap_eq hw0 he'.symm).symm
    intro x hx z hz
    exact congrArg Subtype.val (T.injective ((hUniq x hx).trans (hUniq z hz).symm))
  let w (x : unitSquare) : Rn m := (T.symm x).val
  have hwCont : Continuous w := continuous_subtype_val.comp T.symm.continuous
  have hwMaps : MapsTo w rightSquare D := by
    intro x hx
    refine ⟨(T.symm x).property, ?_⟩
    change g (T.symm x).val ∈ Y
    rw [hConj (T.symm x), T.apply_symm_apply]
    exact mem_image_of_mem (j ∘ multiplicationMapToRange) hx
  let w₀ := leftEdgePoint ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let y₀ := j (multiplicationMapToRange w₀)
  have hFinite := finite_fiber_on_closure_of_piecewiseAffine K hK g hAffine hY y₀
  let q (t : Icc (0 : ℝ) 1) := w (leftEdgePoint t)
  have hInj : Injective q := by
    intro a b he
    have hEq : leftEdgePoint a = leftEdgePoint b := T.symm.injective (Subtype.ext he)
    have ht : a.val = b.val := congrArg (fun z : unitSquare => z.val 1) hEq
    exact Subtype.ext ht
  letI : Infinite ↑(Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  have hInfinite : {z ∈ closure D | g z = y₀}.Infinite := (infinite_range_of_injective hInj).mono (by
    rintro _ ⟨t, rfl⟩
    refine ⟨hwMaps.closure hwCont (leftEdgePoint_mem_closure_rightSquare t), ?_⟩
    have he : multiplicationMapToRange (leftEdgePoint t) = multiplicationMapToRange w₀ :=
      Subtype.ext ((multiplicationMap_eq_zero_of_first_eq_zero rfl).trans
        (multiplicationMap_eq_zero_of_first_eq_zero rfl).symm)
    change g (T.symm (leftEdgePoint t)).val = y₀
    rw [hConj (T.symm (leftEdgePoint t)), T.apply_symm_apply, he])
  exact hInfinite.not_finite hFinite

/-- Coste, Exercise 4.9. No triangulations of the domain and image of
`(x,y) ↦ (x,xy)` on the square make the resulting map simplexwise affine. -/
theorem multiplicationMap_not_triangulable {m n : ℕ} :
    ¬ ∃ (K : SimplicialComplex ℝ (Rn m)) (L : SimplicialComplex ℝ (Rn n)),
      K.faces.Finite ∧ L.faces.Finite ∧
      ∃ (T : K.space ≃ₜ unitSquare) (U : L.space ≃ₜ (multiplicationMap '' unitSquare : Set (Rn 2)))
        (g : Rn m → Rn n),
        (∀ z : K.space, g z.val = (U.symm (multiplicationMapToRange (T z))).val) ∧
          ∀ s : SimplexFace K, ∃ A : Rn m →ᵃ[ℝ] Rn n, EqOn g A s.hull := by
  rintro ⟨K, L, hK, _, T, U, g, hg, hAffine⟩
  exact multiplicationMap_not_piecewiseAffine K hK T (Subtype.val ∘ U.symm)
    (Subtype.val_injective.comp U.symm.injective) g hg hAffine

end LeanOMIN
