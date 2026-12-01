import LeanOMIN.Chapter6.SmoothDefiningEquations
import LeanOMIN.Chapter6.SmoothDecomposition

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace SmoothCellChart

/-- The exhaustion can be added as a last coordinate to realize the
carrier as the projection of a closed smoothly charted carrier. -/
theorem exists_closed_exhaustionGraph {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (T : SmoothCellChart S k d A) (E : DefinableSmoothExhaustion S k T.domain) :
    ∃ (B : Set (Rn (n + 1))) (V : SmoothCellChart S k d B),
      IsClosed B ∧ prefixProjection n 1 B = A ∧ Nonempty (DefinableSmoothExhaustion S k V.domain) := by
  let g (x : Rn n) := scalarToRn1 (E.energy (T.coord x))
  let J (z : Rn d) := Fin.append (T.param z) (scalarToRn1 (E.energy z))
  have hA : S.Definable A := by
    rw [← T.bijOn_param.image_eq]
    exact S.definable_image T.definable_param
  have hg : S.DefinableMap A g := S.definableMap_scalarToRn1_iff.mpr
    (S.definable_comp (T.definable_coord hA) E.definable_energy T.coord_mapsTo)
  have hgSmooth : ContDiffOn ℝ k (g ∘ T.param) T.domain := by
    apply contDiffOn_pi.mpr
    intro i
    refine E.contDiffOn_energy.congr ?_
    intro z hz
    change E.energy (T.coord (T.param z)) = E.energy z
    exact congrArg E.energy (T.leftInvOn_coord hz)
  let V := T.graph hg hgSmooth
  have hImage : graphCell A g = J '' T.domain := by
    calc
      graphCell A g = V.param '' T.domain := V.bijOn_param.image_eq.symm
      _ = J '' T.domain := by
        apply image_congr
        intro z hz
        change Fin.append (T.param z) (scalarToRn1 (E.energy (T.coord (T.param z)))) =
          Fin.append (T.param z) (scalarToRn1 (E.energy z))
        rw [show T.coord (T.param z) = z from T.leftInvOn_coord hz]
  refine ⟨graphCell A g, V, ?_, prefixProjection_graphCell A g, ⟨E⟩⟩
  rw [hImage]
  have hScalar : Continuous scalarToRn1 := continuous_pi fun _ => continuous_id
  have hJ : ContinuousOn J T.domain :=
    (Fin.continuous_append n 1).comp_continuousOn (T.contDiffOn_param.continuousOn.prodMk
      (hScalar.comp_continuousOn E.contDiffOn_energy.continuousOn))
  let height (y : Rn (n + 1)) := y (Fin.natAdd n 0)
  have hHeight : Continuous height := continuous_apply _
  have hHeightJ (z : Rn d) : height (J z) = E.energy z := by
    change Fin.append (T.param z) (scalarToRn1 (E.energy z)) (Fin.natAdd n 0) = _
    rw [Fin.append_right]
    rfl
  apply isClosed_of_closure_subset
  intro y hy
  let a := height y + 1
  let K := {z ∈ T.domain | E.energy z ≤ a}
  have hNear : ∀ᶠ y' in 𝓝 y, height y' < a :=
    (isOpen_lt hHeight continuous_const).mem_nhds (show height y < a by dsimp [a]; linarith)
  have hK : IsClosed (J '' K) :=
    ((E.isCompact_sublevel a).image_of_continuousOn (hJ.mono fun _ hz => hz.1)).isClosed
  have hFreq : ∃ᶠ y' in 𝓝 y, y' ∈ J '' K := by
    refine ((mem_closure_iff_frequently.mp hy).and_eventually hNear).mono ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hza⟩
    rw [hHeightJ] at hza
    exact ⟨z, ⟨hz, hza.le⟩, rfl⟩
  have hY : y ∈ J '' K := hK.closure_subset hFreq.mem_closure
  exact image_mono (fun _ hz => hz.1) hY

end SmoothCellChart

namespace OMinStructure

/-- Coste 6.19. Every definable subset of Euclidean space is the projection
of the zero set of a globally definable function of any finite smoothness
order on one additional coordinate. -/
theorem exists_definable_smooth_defining_equation_projection (S : OMinStructure)
    (k : ℕ) {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    ∃ f : Rn (n + 1) → ℝ, S.DefinableMap (univ : Set (Rn (n + 1))) f ∧ ContDiff ℝ k f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ prefixProjection n 1 {x | f x = 0} = A := by
  classical
  obtain ⟨D, hAdapt, hSmooth, _⟩ := S.hasSmoothCellDecomposition k n [A] (by simpa using hA)
  let cells := D.cells.filter (fun C => decide (C.carrier ⊆ A))
  have hCell (C : {C // C ∈ cells}) : C.val ∈ D.cells ∧ C.val.carrier ⊆ A := by
    have h := List.mem_filter.mp C.property
    exact ⟨h.1, of_decide_eq_true h.2⟩
  have hLift (C : {C // C ∈ cells}) :
      ∃ B : Set (Rn (n + 1)), prefixProjection n 1 B = C.val.carrier ∧
        ∃ f : Rn (n + 1) → ℝ, S.DefinableMap (univ : Set (Rn (n + 1))) f ∧
          ContDiffOn ℝ k f univ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ {x | f x = 0} = B := by
    obtain ⟨T, ⟨E⟩⟩ := (hSmooth C.val (hCell C).1).exists_chart_with_exhaustion
    obtain ⟨B, V, hClosed, hProj, ⟨E'⟩⟩ := T.exists_closed_exhaustionGraph E
    obtain ⟨f, hf, hSmooth, hBounds, hZeros⟩ := V.exists_definable_smooth_defining_equation E'
    rw [hClosed.closure_eq, diff_self, compl_empty] at hSmooth
    exact ⟨B, hProj, f, hf, hSmooth, hBounds, hZeros⟩
  choose B hProj hPiece using hLift
  let sets := cells.attach.map B
  obtain ⟨f, hf, hfSmooth, hBounds, hZeros⟩ :=
    S.exists_smooth_defining_equation_sUnion_list (U := univ) (L := sets)
      (by
        intro X hX
        obtain ⟨C, _, rfl⟩ := List.mem_map.mp hX
        exact hPiece C)
  refine ⟨f, hf, contDiffOn_univ.mp hfSmooth, hBounds, ?_⟩
  rw [hZeros]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨X, hX, hxy⟩ := mem_sUnion.mp hy
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hX
    have hx : x ∈ prefixProjection n 1 (B C) := ⟨y, hxy⟩
    rw [hProj C] at hx
    exact (hCell C).2 hx
  · intro hx
    obtain ⟨C, hC, hxC⟩ := D.cover x
    have hCA : C.carrier ⊆ A := (hAdapt A (by simp) C hC).resolve_right
      (fun hdis => disjoint_left.mp hdis hxC hx)
    let c : {C // C ∈ cells} := ⟨C, List.mem_filter.mpr ⟨hC, decide_eq_true hCA⟩⟩
    have hxB : x ∈ prefixProjection n 1 (B c) := (hProj c).symm ▸ hxC
    obtain ⟨y, hy⟩ := hxB
    exact ⟨y, mem_sUnion.mpr ⟨B c, List.mem_map.mpr ⟨c, List.mem_attach _ _, rfl⟩, hy⟩⟩

end OMinStructure

end LeanOMIN
