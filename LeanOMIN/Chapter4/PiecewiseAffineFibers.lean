import LeanOMIN.Chapter4.SimplexFaces
import Mathlib.Topology.Order.IntermediateValue

open Set Function Geometry Topology

namespace LeanOMIN

private theorem infinite_affineFiber_of_collision {m n : ℕ} {Q : Set (Rn m)}
    {f : Rn m →ᵃ[ℝ] Rn n} {z x y : Rn m} (hz : z ∈ intrinsicInterior ℝ Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (he : f x = f y) :
    {w ∈ Q | f w = f z}.Infinite := by
  let P := affineSpan ℝ Q
  let d : Rn m := x -ᵥ y
  have hd : d ∈ P.direction := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ Q hx) (subset_affineSpan ℝ Q hy)
  have hdNe : d ≠ 0 := fun h => hne (vsub_eq_zero_iff_eq.mp h)
  have hdZero : f.linear d = 0 := by
    change f.linear (x -ᵥ y) = 0
    rw [f.linearMap_vsub, he, vsub_self]
  have hzP := subset_affineSpan ℝ Q (intrinsicInterior_subset hz)
  let p (r : ℝ) : P := ⟨r • d +ᵥ z, AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem r hd) hzP⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    exact (continuous_id.smul continuous_const).add continuous_const
  let U := p ⁻¹' interior ((Subtype.val : P → Rn m) ⁻¹' Q)
  have hU : IsOpen U := isOpen_interior.preimage hp
  have hzU : (0 : ℝ) ∈ U := by
    obtain ⟨w, hw, hEq⟩ := mem_intrinsicInterior.mp hz
    have hp0 : p 0 = w := Subtype.ext (by simpa only [p, zero_smul, zero_vadd] using hEq.symm)
    change p 0 ∈ interior ((Subtype.val : P → Rn m) ⁻¹' Q)
    rwa [hp0]
  obtain ⟨a, b, hab, hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hzU)
  have hInj : Injective (fun r : ℝ => (p r).val) := by
    intro r s hs
    change (r • d + z) = (s • d + z) at hs
    exact smul_left_injective ℝ hdNe (add_right_cancel hs)
  apply ((Ioo_infinite (hab.1.trans hab.2)).image hInj.injOn).mono
  rintro _ ⟨r, hr, rfl⟩
  have hrInterior : p r ∈ interior ((Subtype.val : P → Rn m) ⁻¹' Q) := hSub hr
  have hrQ : p r ∈ (Subtype.val : P → Rn m) ⁻¹' Q := interior_subset hrInterior
  refine ⟨hrQ, ?_⟩
  change f (r • d +ᵥ z) = f z
  rw [f.map_vadd, map_smul, hdZero, smul_zero, zero_vadd]

/-- If every fiber over `Y` of a map which is affine on each simplex is
finite, every fiber on the closure of the inverse image of `Y` is finite. -/
theorem finite_fiber_on_closure_of_piecewiseAffine {m n : ℕ}
    (K : SimplicialComplex ℝ (Rn m)) (hFinite : K.faces.Finite) (f : Rn m → Rn n)
    (hAffine : ∀ s : SimplexFace K, ∃ A : Rn m →ᵃ[ℝ] Rn n, EqOn f A s.hull)
    {Y : Set (Rn n)} (hFiniteFibers : ∀ y ∈ Y, {x ∈ K.space | f x = y}.Finite) (y : Rn n) :
    {x ∈ closure {z ∈ K.space | f z ∈ Y} | f x = y}.Finite := by
  let D := {z ∈ K.space | f z ∈ Y}
  let F : Set (SimplexFace K) := {s | ∃ z ∈ s.interior, f z ∈ Y}
  letI : Finite (SimplexFace K) := hFinite
  have hF : F.Finite := F.toFinite
  have hInjective (s : SimplexFace K) (hs : s ∈ F) : InjOn f s.hull := by
    obtain ⟨z, hz, hzY⟩ := hs
    obtain ⟨A, hA⟩ := hAffine s
    intro x hx w hw he
    by_contra hn
    have hEq : A x = A w := (hA hx).symm.trans (he.trans (hA hw))
    have hInf := infinite_affineFiber_of_collision hz hx hw hn hEq
    have hSub : {u ∈ s.hull | A u = A z} ⊆ {u ∈ K.space | f u = f z} := fun _ h =>
      ⟨s.hull_subset_space h.1, (hA h.1).trans (h.2.trans (hA (s.interior_subset_hull hz)).symm)⟩
    exact hInf.not_finite ((hFiniteFibers _ hzY).subset hSub)
  have hClosed : IsClosed (⋃ s ∈ F, s.hull) := hF.isClosed_biUnion (fun s _ => s.compact_hull.isClosed)
  have hCover : closure D ⊆ ⋃ s ∈ F, s.hull := by
    apply closure_minimal _ hClosed
    intro x hx
    obtain ⟨s, hs, _⟩ := SimplexFace.existsUnique_of_mem_space hFinite hx.1
    exact mem_iUnion₂.mpr ⟨s, ⟨x, hs, hx.2⟩, s.interior_subset_hull hs⟩
  have hFibers : (⋃ s ∈ F, {x ∈ s.hull | f x = y}).Finite := hF.biUnion (fun s hs => by
    apply Set.Subsingleton.finite
    intro x hx z hz
    exact hInjective s hs hx.1 hz.1 (hx.2.trans hz.2.symm))
  refine hFibers.subset ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hCover hx.1)
  exact mem_iUnion₂.mpr ⟨s, hs, hxs, hx.2⟩

end LeanOMIN
