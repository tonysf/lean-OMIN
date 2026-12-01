import LeanOMIN.Chapter6.ContinuousCellSections
import LeanOMIN.Chapter6.ManifoldRegularProjection
import LeanOMIN.Chapter6.OpenProjectionSections
import Mathlib.Data.Fintype.Pi

open Set Function Filter
open scoped Topology

namespace LeanOMIN.IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

private theorem regularProjectionLocus_eq_inter_open (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) (e : Fin d ↪ Fin n) :
    ∃ U : Set (Rn n), S.Definable U ∧ IsOpen U ∧ A ∩ U = regularProjectionLocus A e := by
  let R := regularProjectionLocus A e
  let B := A \ R
  let U := (closure B)ᶜ
  have hB : S.Definable B := S.definable_inter hM.definable_carrier
    (S.definable_compl (S.definable_regularProjectionLocus hM.definable_carrier e))
  refine ⟨U, S.definable_compl (S.definableClosure hB), isClosed_closure.isOpen_compl, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    exact hx.2 (subset_closure (show x ∈ B from ⟨hx.1, hn⟩))
  · intro hx
    refine ⟨hx.1, ?_⟩
    obtain ⟨r, hr, T, hCoord⟩ := hM.exists_ball_chart_of_regularProjection hk hx
    have hR : A ∩ Metric.ball x r ⊆ R := by
      intro y hy
      have h := T.mem_regularProjectionLocus hk Metric.isOpen_ball hy
      rwa [hCoord] at h
    intro hCl
    have hFreq := (mem_closure_iff_frequently.mp hCl).and_eventually (Metric.ball_mem_nhds x hr)
    obtain ⟨y, hyB, hyBall⟩ := hFreq.exists
    exact hyB.2 (hR ⟨hyB.1, hyBall⟩)

private theorem locally_injOn_regularProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) (e : Fin d ↪ Fin n) :
    ∀ x ∈ regularProjectionLocus A e, ∃ r > 0,
      InjOn (freeCoordinateProjection e) (regularProjectionLocus A e ∩ Metric.ball x r) := by
  intro x hx
  obtain ⟨r, hr, T, hCoord⟩ := hM.exists_ball_chart_of_regularProjection hk hx
  have hInv : LeftInvOn T.param (freeCoordinateProjection e) (A ∩ Metric.ball x r) := by
    intro y hy
    simpa only [freeCoordinateProjection_apply, ← hCoord, SmoothCellChart.coord] using T.rightInvOn_coord hy
  have hSub : regularProjectionLocus A e ∩ Metric.ball x r ⊆ A ∩ Metric.ball x r :=
    fun _ hy => ⟨hy.1.1, hy.2⟩
  exact ⟨r, hr, hInv.injOn.mono hSub⟩

/-- Local coordinates with a fixed projection glue to a single chart on
any definable open restriction where the projection is injective. -/
theorem exists_chart_of_injOn_regularProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {e : Fin d ↪ Fin n} {U : Set (Rn n)} (hUDef : S.Definable U) (hU : IsOpen U)
    (hReg : A ∩ U ⊆ regularProjectionLocus A e)
    (hInj : InjOn (freeCoordinateProjection e) (A ∩ U)) :
    ∃ T : SmoothCellChart S k d (A ∩ U), T.coordinates = e := by
  let C := A ∩ U
  let π := freeCoordinateProjection e
  let g := invFunOn π C
  have hC : S.Definable C := S.definable_inter hM.definable_carrier hUDef
  have hLeft : LeftInvOn g π C := hInj.leftInvOn_invFunOn
  have hLocal (z : Rn d) (hz : z ∈ π '' C) :
      (π '' C ∈ 𝓝 z) ∧ ContDiffAt ℝ k g z := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨r, hr, T, hCoord⟩ := hM.exists_ball_chart_of_regularProjection hk (hReg hx)
    let V := T.domain ∩ T.param ⁻¹' U
    have hV : IsOpen V := T.contDiffOn_param.continuousOn.isOpen_inter_preimage T.isOpen_domain hU
    have hxB : x ∈ A ∩ Metric.ball x r := ⟨hx.1, Metric.mem_ball_self hr⟩
    have hπx : π x = T.coord x := by simp only [π, freeCoordinateProjection_apply, SmoothCellChart.coord, hCoord]
    have hzV : π x ∈ V := by
      rw [hπx]
      refine ⟨T.coord_mapsTo hxB, ?_⟩
      change T.param (T.coord x) ∈ U
      rw [T.rightInvOn_coord hxB]
      exact hx.2
    have hMap (y : Rn d) (hy : y ∈ V) : T.param y ∈ C :=
      ⟨(T.bijOn_param.mapsTo hy.1).1, hy.2⟩
    have hRound (y : Rn d) (hy : y ∈ V) : π (T.param y) = y := by
      simpa only [π, freeCoordinateProjection_apply, ← hCoord, SmoothCellChart.coord] using T.leftInvOn_coord hy.1
    have hVSub : V ⊆ π '' C := fun y hy => ⟨T.param y, hMap y hy, hRound y hy⟩
    have hg : ContDiffOn ℝ k g V := (T.contDiffOn_param.mono inter_subset_left).congr
      (fun y hy => by
        have he := hLeft (hMap y hy)
        change g (π (T.param y)) = T.param y at he
        rwa [hRound y hy] at he)
    exact ⟨mem_of_superset (hV.mem_nhds hzV) hVSub, hg.contDiffAt (hV.mem_nhds hzV)⟩
  have hOpen : IsOpen (π '' C) := isOpen_iff_mem_nhds.mpr fun z hz => (hLocal z hz).1
  have hg : ContDiffOn ℝ k g (π '' C) := fun z hz => (hLocal z hz).2.contDiffWithinAt
  exact ⟨SmoothCellChart.ofProjectionLeftInverse e hC hOpen hLeft hg, rfl⟩

private theorem exists_finite_chart_cover_regularProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) (e : Fin d ↪ Fin n) :
    ∃ (N : ℕ) (U : Fin N → Set (Rn n)),
      (∀ i, S.Definable (U i) ∧ IsOpen (U i) ∧
        Nonempty (SmoothCellChart S k d (A ∩ U i))) ∧ regularProjectionLocus A e ⊆ ⋃ i, U i := by
  let R := regularProjectionLocus A e
  let π := freeCoordinateProjection e
  have hR : S.Definable R := S.definable_regularProjectionLocus hM.definable_carrier e
  have hπ : S.DefinableMap R π := S.definableMap_coordinateEmbedding e hR
  have hLocal := hM.locally_injOn_regularProjection hk e
  obtain ⟨N, C, s, hC, hRC⟩ := S.exists_continuous_sections_of_locally_injective hR hπ hLocal
  have hExt (i : Fin N) := S.exists_relativelyOpen_injOn_of_continuous_section hR
    (hC i).2.1 (hC i).1 hπ (dist_freeCoordinateProjection_le e)
    (hC i).2.2.2.1 (hC i).2.2.2.2 (fun x hx => hLocal x ((hC i).1 hx))
  choose V hVDef hVOpen hCV hVInj using hExt
  obtain ⟨W, hWDef, hWOpen, hW⟩ := hM.regularProjectionLocus_eq_inter_open hk e
  let U (i : Fin N) := W ∩ V i
  have hAU (i : Fin N) : A ∩ U i = R ∩ V i := by
    change A ∩ (W ∩ V i) = R ∩ V i
    rw [← inter_assoc, hW]
  have hUDef (i : Fin N) : S.Definable (U i) := S.definable_inter hWDef (hVDef i)
  have hUOpen (i : Fin N) : IsOpen (U i) := hWOpen.inter (hVOpen i)
  refine ⟨N, U, fun i => ⟨hUDef i, hUOpen i, ?_⟩, ?_⟩
  · have hReg : A ∩ U i ⊆ R := (hAU i).le.trans inter_subset_left
    have hInj : InjOn π (A ∩ U i) := (hVInj i).mono (hAU i).le
    obtain ⟨T, _⟩ := hM.exists_chart_of_injOn_regularProjection hk (hUDef i) (hUOpen i) hReg hInj
    exact ⟨T⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hRC hx)
    have hxW : x ∈ A ∩ W := by rw [hW]; exact hx
    exact mem_iUnion.mpr ⟨i, ⟨hxW.2, (hCV i hi).2⟩⟩

/-- A positive-order definable smooth manifold has a finite atlas of
free-coordinate charts on definable ambient open neighborhoods. -/
theorem exists_finite_smooth_atlas (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (Rn n)),
      (∀ i, S.Definable (U i) ∧ IsOpen (U i) ∧
        Nonempty (SmoothCellChart S k d (A ∩ U i))) ∧ A ⊆ ⋃ i, U i := by
  classical
  choose N U hU hCover using fun e : Fin d ↪ Fin n => hM.exists_finite_chart_cover_regularProjection hk e
  let I := Σ e : Fin d ↪ Fin n, Fin (N e)
  let V (i : I) := U i.1 i.2
  refine ⟨I, inferInstance, V, fun i => hU i.1 i.2, ?_⟩
  intro x hx
  obtain ⟨O, hxO, hO, ⟨T⟩⟩ := hM.local_chart x hx
  have hReg := T.mem_regularProjectionLocus hk hO ⟨hx, hxO⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover T.coordinates hReg)
  exact mem_iUnion.mpr ⟨⟨T.coordinates, i⟩, hi⟩

end LeanOMIN.IsDefinableSmoothManifold
