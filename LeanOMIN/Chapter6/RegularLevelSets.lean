import LeanOMIN.Chapter6.FreeCoordinatesSubmodule

open Set Function
open scoped Topology

namespace LeanOMIN.OMinStructure

/-- Near a point with surjective differential, a level of a definable
smooth map has a free-coordinate chart of the expected dimension. -/
theorem exists_ball_chart_regularLevel (S : OMinStructure) {k m n : ℕ}
    (hk : 0 < k) {Ω : Set (Rn n)} {F : Rn n → Rn m} {a : Rn m}
    (hΩ : IsOpen Ω) (hF : S.DefinableMap Ω F) (hFs : ContDiffOn ℝ k F Ω)
    {x : Rn n} (hx : x ∈ {y ∈ Ω | F y = a}) (hReg : Surjective (fderiv ℝ F x)) :
    ∃ r > 0, Nonempty (SmoothCellChart S k (n - m) ({y ∈ Ω | F y = a} ∩ Metric.ball x r)) := by
  let A := {x ∈ Ω | F x = a}
  have hA : S.Definable A := S.definable_preimageOn hF (S.definable_singleton a)
  let L := fderiv ℝ F x
  obtain ⟨e, D, hD⟩ := exists_equiv_prod_freeCoordinates_of_surjective L hReg
  let π := freeCoordinateProjection e
  let Ψ (z : Rn n) := (π z, F z)
  have hΨ : ContDiffOn ℝ k Ψ Ω := π.contDiff.contDiffOn.prodMk hFs
  have hxΩ := hΩ.mem_nhds hx.1
  have hΨs : ContDiffAt ℝ k Ψ x := hΨ.contDiffAt hxΩ
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk
  have hFsAt : HasFDerivAt F L x := ((hFs.contDiffAt hxΩ).differentiableAt hk').hasFDerivAt
  have hDL : (D : Rn n →L[ℝ] Rn (n - m) × Rn m) = π.prod L :=
    ContinuousLinearMap.ext hD
  have hFD : HasFDerivAt Ψ (D : Rn n →L[ℝ] Rn (n - m) × Rn m) x := by
    rw [hDL]
    exact π.hasFDerivAt.prodMk hFsAt
  let E := hΨs.toOpenPartialHomeomorph Ψ hFD hk'
  have hxE : x ∈ E.source := hΨs.mem_toOpenPartialHomeomorph_source hFD hk'
  have hΨxE : Ψ x ∈ E.target := hΨs.image_mem_toOpenPartialHomeomorph_target hFD hk'
  have hEΨx : E.symm (Ψ x) = x := E.left_inv hxE
  have hES : ContDiffAt ℝ k E.symm (Ψ x) := hΨs.to_localInverse hFD hk'
  obtain ⟨N, hN, hNdiff⟩ := hES.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVN, hVOpen, hxV⟩ := mem_nhds_iff.mp hN
  let W := (E.target ∩ E.symm ⁻¹' Ω) ∩ V
  have hW : IsOpen W := (E.continuousOn_symm.isOpen_inter_preimage E.open_target hΩ).inter hVOpen
  have hxW : Ψ x ∈ W := ⟨⟨hΨxE, show E.symm (Ψ x) ∈ Ω from hEΨx.symm ▸ hx.1⟩, hxV⟩
  let O := (Ω ∩ Ψ ⁻¹' W) ∩ E.source
  have hO : IsOpen O := (hΨ.continuousOn.isOpen_inter_preimage hΩ hW).inter E.open_source
  have hxO : x ∈ O := ⟨⟨hx.1, hxW⟩, hxE⟩
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO x hxO
  let C := A ∩ Metric.ball x r
  have hC : S.Definable C := S.definable_inter hA (S.definableOpenBall x r)
  let p (z : Rn (n - m)) := (z, a)
  let U := p ⁻¹' W
  let g := E.symm ∘ p
  have hp : ContDiff ℝ k p := contDiff_id.prodMk contDiff_const
  have hU : IsOpen U := hW.preimage hp.continuous
  have hg : ContDiffOn ℝ k g U :=
    (hNdiff.mono (show W ⊆ N from fun _ hz => hVN hz.2)).comp hp.contDiffOn (fun _ hz => hz)
  have hLeft : LeftInvOn g π C := by
    intro y hy
    have hInv := E.left_inv (hBall hy.2).2
    change E.symm (π y, F y) = y at hInv
    rw [show F y = a from hy.1.2] at hInv
    exact hInv
  have hImg : π '' C = U ∩ g ⁻¹' Metric.ball x r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · have hyW := (hBall hy.2).1.2
        change (π y, F y) ∈ W at hyW
        change (π y, a) ∈ W
        rwa [show F y = a from hy.1.2] at hyW
      · change g (π y) ∈ Metric.ball x r
        rw [hLeft hy]
        exact hy.2
    · rintro ⟨hz, hzBall⟩
      have hzW : p z ∈ W := hz
      have hInv : Ψ (g z) = (z, a) := E.right_inv hzW.1.1
      refine ⟨g z, ⟨⟨hzW.1.2, congrArg Prod.snd hInv⟩, hzBall⟩, congrArg Prod.fst hInv⟩
  have hOpen : IsOpen (π '' C) := by
    rw [hImg]
    exact hg.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hg' : ContDiffOn ℝ k g (π '' C) := by
    rw [hImg]
    exact hg.mono inter_subset_left
  exact ⟨r, hr, ⟨SmoothCellChart.ofProjectionLeftInverse e hC hOpen hLeft hg'⟩⟩

/-- Every regular level of a definable smooth map is a definable smooth
manifold of the expected dimension. -/
theorem isDefinableSmoothManifold_regularLevel (S : OMinStructure) {k m n : ℕ}
    (hk : 0 < k) {Ω : Set (Rn n)} {F : Rn n → Rn m} {a : Rn m}
    (hΩ : IsOpen Ω) (hF : S.DefinableMap Ω F) (hFs : ContDiffOn ℝ k F Ω)
    (hReg : ∀ x ∈ Ω, F x = a → Surjective (fderiv ℝ F x)) :
    IsDefinableSmoothManifold S k (n - m) {x ∈ Ω | F x = a} := by
  refine ⟨S.definable_preimageOn hF (S.definable_singleton a), ?_⟩
  intro x hx
  obtain ⟨r, hr, T⟩ := S.exists_ball_chart_regularLevel hk hΩ hF hFs hx (hReg x hx.1 hx.2)
  exact ⟨Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball, T⟩

end LeanOMIN.OMinStructure
