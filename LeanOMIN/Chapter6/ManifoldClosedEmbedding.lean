import LeanOMIN.Chapter6.DefinableSmoothManifold

open Set Function

namespace LeanOMIN.IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

private theorem contDiff_prefix :
    ContDiff ℝ k (fun z : Rn (n + 1) => (splitAtEquiv n 1 z).1) :=
  contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) => ℝ) (Fin.castAdd 1 i)).contDiff

/-- Taking the graph of a definable smooth scalar map preserves the
manifold order and dimension. -/
theorem graph (hM : IsDefinableSmoothManifold S k d A) {f : Rn n → ℝ}
    (hf : S.DefinableMap A f) (hfs : ContDiffOn ℝ k f A) :
    IsDefinableSmoothManifold S k d (graphCell A (scalarToRn1 ∘ f)) := by
  let base : Rn (n + 1) → Rn n := fun z => (splitAtEquiv n 1 z).1
  let g := scalarToRn1 ∘ f
  have hg := S.definableMap_scalarToRn1_iff.mpr hf
  have hgSmooth : ContDiffOn ℝ k g A := contDiffOn_pi.mpr fun _ => hfs
  refine ⟨S.definableGraphCell hg, ?_⟩
  intro z hz
  have hBaseA : base z ∈ A := (mem_graphCell.mp hz).1
  obtain ⟨U, hzU, hU, ⟨T⟩⟩ := hM.local_chart (base z) hBaseA
  have hDef : S.Definable (A ∩ U) := by
    rw [← T.bijOn_param.image_eq]
    exact S.definable_image T.definable_param
  have hGraph : graphCell A g ∩ base ⁻¹' U = graphCell (A ∩ U) g := by
    ext z'
    simp only [mem_inter_iff, mem_graphCell, mem_preimage, base]
    tauto
  have hPull : ContDiffOn ℝ k (g ∘ T.param) T.domain := hgSmooth.comp T.contDiffOn_param
    (T.bijOn_param.mapsTo.mono_right inter_subset_left)
  refine ⟨base ⁻¹' U, hzU, hU.preimage (contDiff_prefix (k := k)).continuous, ?_⟩
  exact ⟨hGraph.symm ▸ T.graph (S.definable_restrict inter_subset_left hDef hg) hPull⟩

/-- Coste 6.18. Every definable smooth manifold is definably smoothly
diffeomorphic to a closed manifold of the same intrinsic dimension in
one extra coordinate, with the prefix projection as inverse. -/
theorem exists_definable_closed_smooth_embedding
    (hM : IsDefinableSmoothManifold S k d A) :
    ∃ (B : Set (Rn (n + 1))) (e : Rn n → Rn (n + 1)), IsClosed B ∧
      IsDefinableSmoothManifold S k d B ∧
      S.DefinableMap A e ∧ ContDiffOn ℝ k e A ∧ BijOn e A B ∧
      S.DefinableMap B (fun z => (splitAtEquiv n 1 z).1) ∧
      ContDiff ℝ k (fun z : Rn (n + 1) => (splitAtEquiv n 1 z).1) ∧
      InvOn (fun z => (splitAtEquiv n 1 z).1) e A B ∧ prefixProjection n 1 B = A := by
  obtain ⟨f, hf, hfs, hClosed, hProj⟩ :=
    S.exists_definable_closed_graph_of_isLocallyClosed k hM.definable_carrier hM.isLocallyClosed
  have hF : ContDiffOn ℝ k f A := hfs.mono (fun _ hx ha => ha.2 hx)
  let g := scalarToRn1 ∘ f
  let B := graphCell A g
  let e (x : Rn n) := Fin.append x (g x)
  have hB := hM.graph hf hF
  have hId : S.DefinableMap A id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) hM.definable_carrier
  have heDef : S.DefinableMap A e :=
    definableMap_append hId (S.definableMap_scalarToRn1_iff.mpr hf)
  have heSmooth : ContDiffOn ℝ k e A := by
    apply contDiffOn_pi.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [e, Fin.append_left] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.contDiffOn
    · intro j
      simpa only [e, Fin.append_right, g, comp_apply, scalarToRn1] using hF
  have hLeft : LeftInvOn (fun z => (splitAtEquiv n 1 z).1) e A := by
    intro x _
    simp only [e, splitAtEquiv_fin_append]
  have hRight : RightInvOn (fun z => (splitAtEquiv n 1 z).1) e B := by
    intro z hz
    obtain ⟨_, hHeight⟩ := mem_graphCell.mp hz
    change Fin.append (splitAtEquiv n 1 z).1 (g (splitAtEquiv n 1 z).1) = z
    rw [← hHeight, ← splitAtEquiv_symm_apply]
    exact (splitAtEquiv n 1).symm_apply_apply z
  have hBij : BijOn e A B :=
    ⟨fun x hx => fin_append_mem_graphCell.mpr ⟨hx, rfl⟩, hLeft.injOn,
      fun z hz => ⟨(splitAtEquiv n 1 z).1, (mem_graphCell.mp hz).1, hRight hz⟩⟩
  exact ⟨B, e, hClosed, hB, heDef, heSmooth, hBij,
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hB.definable_carrier,
    contDiff_prefix, ⟨hLeft, hRight⟩, hProj⟩

end LeanOMIN.IsDefinableSmoothManifold
