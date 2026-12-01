import LeanOMIN.Chapter3.DefinablePaths
import LeanOMIN.Chapter6.OneVariableSmoothness
import LeanOMIN.Chapter6.ParametricDerivatives

open Set Filter Topology

namespace LeanOMIN

/-- The derivative in coordinate `i`, with all other coordinates fixed. -/
def HasCoordinatePartial {n : ℕ} (f : Rn n → ℝ) (i : Fin n) (x : Rn n) (d : ℝ) : Prop :=
  HasDerivAt (fun t => f (Function.update x i t)) d (x i)

/-- The real-valued partial derivative, using Mathlib's convention at points
where the derivative does not exist. -/
noncomputable def coordinatePartial {n : ℕ} (f : Rn n → ℝ) (i : Fin n) (x : Rn n) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

namespace OMinStructure

/-- Updating one coordinate by a real parameter is definable jointly in the
original vector and the new coordinate. -/
theorem definableMap_update_coordinate (S : OMinStructure) {n : ℕ} (i : Fin n) :
    S.DefinableMap (univ : Set (Rn n × ℝ)) (fun p => Function.update p.1 i p.2) := by
  have hU : DefinableSetOf S.Definable (univ : Set (Rn n × ℝ)) := S.definable_univ
  apply OMinStructure.definableMap_of_coordinateRn hU
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using S.definableCoordinateEval (Fin.last n)
  · simpa only [Function.update_of_ne hj] using S.definableCoordinateEval (Fin.castAdd 1 j)

/-- The coordinate partial derivative relation of a definable real-valued
map on an open definable domain is definable. -/
theorem definableHasCoordinatePartial (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) (i : Fin n) :
    DefinableSetOf S.Definable {p : Rn n × ℝ | p.1 ∈ A ∧ HasCoordinatePartial f i p.1 p.2} := by
  let update (p : Rn n × ℝ) := Function.update p.1 i p.2
  let U := {p : Rn n × ℝ | update p ∈ A}
  let g (p : Rn n × ℝ) := f (update p)
  have hUpdate : S.DefinableMap (univ : Set (Rn n × ℝ)) update := S.definableMap_update_coordinate i
  have hU : DefinableSetOf S.Definable U := by
    simpa only [U, mem_univ, true_and] using S.definable_preimageOn hUpdate hA
  have hg : S.DefinableMap U g :=
    S.definable_comp (S.definable_restrict (subset_univ U) hU hUpdate) hf (fun _ hp => hp)
  have hNear (x : Rn n) (hx : (x, x i) ∈ U) : {t | (x, t) ∈ U} ∈ 𝓝 (x i) := by
    have hcont : Continuous (fun t : ℝ => Function.update x i t) := continuous_const.update i continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hx)
  have h := S.definableHasDerivAt_family (center := fun x => x i) hU hg (S.definableCoordinateEval i) hNear
  convert h using 1
  ext p
  change (p.1 ∈ A ∧ HasCoordinatePartial f i p.1 p.2) ↔
    update (p.1, p.1 i) ∈ A ∧ HasCoordinatePartial f i p.1 p.2
  simp [update]

/-- The domain on which a coordinate partial derivative exists is definable. -/
theorem definableCoordinatePartialLocus (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) (i : Fin n) :
    S.Definable {x ∈ A | DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} := by
  have h := S.definable_existsLast (P := fun x d => x ∈ A ∧ HasCoordinatePartial f i x d)
    (S.definableHasCoordinatePartial hA hOpen hf i)
  convert h using 1
  ext x
  exact ⟨fun h => ⟨coordinatePartial f i x, h.1, h.2.hasDerivAt⟩,
    fun ⟨_, hx, hd⟩ => ⟨hx, hd.differentiableAt⟩⟩

/-- The partial derivative is a definable scalar map where it exists. -/
theorem definableMap_coordinatePartial (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ}
    (hA : S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) (i : Fin n) :
    S.DefinableMap {x ∈ A | DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)}
      (coordinatePartial f i) := by
  have he : rawGraph {x ∈ A | DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)}
      (coordinatePartial f i) = {p : Rn n × ℝ | p.1 ∈ A ∧ HasCoordinatePartial f i p.1 p.2} := by
    ext ⟨x, d⟩
    change ((x ∈ A ∧ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)) ∧
      d = coordinatePartial f i x) ↔ x ∈ A ∧ HasCoordinatePartial f i x d
    exact ⟨fun ⟨⟨hx, hd⟩, h⟩ => ⟨hx, h.symm ▸ hd.hasDerivAt⟩,
      fun ⟨hx, hd⟩ => ⟨⟨hx, hd.differentiableAt⟩, hd.deriv.symm⟩⟩
  change DefinableSetOf S.Definable (rawGraph _ _)
  rw [he]
  exact S.definableHasCoordinatePartial hA hOpen hf i

/-- The set where an individual coordinate partial derivative fails to
exist has empty interior. -/
theorem interior_not_coordinatePartial_eq_empty (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    {f : Rn n → ℝ} (hf : S.DefinableMap A f) (i : Fin n) :
    interior {x ∈ A | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} = ∅ := by
  let Bad := {x ∈ A | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)}
  by_contra h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
  let line (t : ℝ) := Function.update x i t
  have hLine : Continuous line := continuous_const.update i continuous_id
  have hx' : x i ∈ line ⁻¹' interior Bad := by
    simpa [line] using hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hLine) (x i) hx'
  rw [Real.ball_eq_Ioo] at hball
  let U := Ioo (x i - r) (x i + r)
  have hU : DefinableSetOf S.Definable U := S.definableIoo _ _
  have hid : S.DefinableMap U (fun t : ℝ => t) :=
    S.definable_restrict (subset_univ U) hU (by simpa only [one_mul, add_zero] using S.definableRealAffine 1 0)
  have hlineDef : S.DefinableMap U line := by
    apply S.definable_comp (S.definableMap_prodMk (S.definable_const U x hU) hid)
      (S.definableMap_update_coordinate i) (mapsTo_univ _ _)
  have hg : S.DefinableMap U (fun t => f (line t)) :=
    S.definable_comp hlineDef hf (fun _ ht => (interior_subset (hball ht)).1)
  have hFin := S.finite_not_differentiableAt hU isOpen_Ioo hg
  have hSub : U ⊆ {t ∈ U | ¬ DifferentiableAt ℝ (fun t => f (line t)) t} := by
    intro t ht
    have hBad : line t ∈ Bad := interior_subset (hball ht)
    refine ⟨ht, ?_⟩
    simpa only [line, Function.update_self, Function.update_idem] using hBad.2
  exact (Set.Ioo_infinite ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))).not_finite (hFin.subset hSub)

end OMinStructure

end LeanOMIN
