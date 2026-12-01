import LeanOMIN.Chapter2.MonotoneSliceContinuity
import LeanOMIN.Chapter2.ParametricContinuity
import LeanOMIN.Chapter2.PiecewiseContinuityStep
import LeanOMIN.Chapter2.UniformRadius

open Set

namespace LeanOMIN

private def boxCoordinates (m : ℕ) : (Rn m × ℝ) ≃ₜ Rn (m + 1) :=
  let e : ℝ ≃ₜ Rn 1 :=
    ⟨realEquivRn1, continuous_pi fun _ => continuous_id, continuous_apply 0⟩
  (Homeomorph.prodCongr (Homeomorph.refl _) e).trans (Fin.appendHomeomorph m 1)

private theorem exists_ball_interval_subset {m : ℕ} {W : Set (Rn m × ℝ)}
    (hW : IsOpen W) {x : Rn m} {t : ℝ} (hxt : (x, t) ∈ W) :
    ∃ (r a b : ℝ), 0 < r ∧ t ∈ Ioo a b ∧ Metric.ball x r ×ˢ Ioo a b ⊆ W := by
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hxt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hint⟩ := Metric.mem_nhds_iff.mp hV
  rw [Real.ball_eq_Ioo] at hint
  exact ⟨r, t - s, t + s, hr, ⟨sub_lt_self _ hs, lt_add_of_pos_right _ hs⟩,
    fun p hp => hsub ⟨hball hp.1, hint hp.2⟩⟩

/-- Coste's open-box continuity argument after the vertical monotone intervals
have been synchronized. Lower-dimensional open continuity makes the horizontal
continuity locus relatively dense, and cell decomposition extracts an open piece. -/
theorem OMinStructure.exists_continuous_subbox_of_monotone_slices (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (hBelow : S.OpenSubsetContinuity m)
    (hCD : S.HasRecursiveCellDecomposition (m + 1))
    {U : Set (Rn m)} (hU : S.Definable U) (hUopen : IsOpen U) (hUne : U.Nonempty)
    {a b : ℝ} (hab : a < b) {f : Rn m × ℝ → ℝ}
    (hf : S.DefinableMap (U ×ˢ Ioo a b) f)
    (hVertical : ∀ x ∈ U, ContinuousOn (fun t => f (x, t)) (Ioo a b) ∧
      (MonotoneOn (fun t => f (x, t)) (Ioo a b) ∨
       AntitoneOn (fun t => f (x, t)) (Ioo a b))) :
    ∃ (x : Rn m) (r c d : ℝ), 0 < r ∧ c < d ∧
      Metric.ball x r ×ˢ Ioo c d ⊆ U ×ˢ Ioo a b ∧
      ContinuousOn f (Metric.ball x r ×ˢ Ioo c d) := by
  let A := U ×ˢ Ioo a b
  let H := {p ∈ A | ContinuousWithinAt (fun y => f (y, p.2)) U p.1}
  have hH : DefinableSetOf S.Definable H := by
    have h := S.definableHorizontalContinuityLocus hf
    convert h using 1
    ext p
    change (p ∈ A ∧ ContinuousWithinAt (fun y => f (y, p.2)) U p.1) ↔
      p ∈ A ∧ ContinuousWithinAt (fun y => f (y, p.2)) {y | (y, p.2) ∈ A} p.1
    apply and_congr_right
    intro hp
    have he : {y | (y, p.2) ∈ A} = U := by
      ext y
      change (y ∈ U ∧ p.2 ∈ Ioo a b) ↔ y ∈ U
      exact and_iff_left hp.2
    rw [he]
  let e := boxCoordinates m
  let A' := encodeSet (Rn m × ℝ) A
  let H' := encodeSet (Rn m × ℝ) H
  have hA' : S.Definable A' := S.definable_prod hU (S.definableIoo a b)
  have hAopen : IsOpen A' := (hUopen.prod isOpen_Ioo).preimage e.symm.continuous
  obtain ⟨p, hp⟩ := hUne.prod (nonempty_Ioo.mpr hab)
  have hAne : A'.Nonempty := ⟨e p, by
    change e.symm (e p) ∈ A
    simpa only [e.symm_apply_apply] using hp⟩
  obtain ⟨D, hadapt, hCells⟩ := hCD [A', H'] (by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA'
    · obtain rfl := List.mem_singleton.mp hB
      exact hH)
  obtain ⟨z, hzA, C, hC, hdim, hzC⟩ :=
    dense_iff_inter_open.mp (D.dense_fullDimension hCells) A' hAopen hAne
  have hCA : C.carrier ⊆ A' := (hadapt A' (by simp) C hC).resolve_right
    (fun hdis => disjoint_left.mp hdis hzC hzA)
  have hCopen := (hCells C hC).isOpen_iff_dimension_eq.mpr hdim
  let W := e ⁻¹' C.carrier
  have hWA : W ⊆ A := by
    intro q hq
    have h := hCA hq
    change e.symm (e q) ∈ A at h
    simpa only [e.symm_apply_apply] using h
  have hWopen : IsOpen W := hCopen.preimage e.continuous
  rcases hpz : e.symm z with ⟨x, t⟩
  have hxtW : (x, t) ∈ W := by
    change e (x, t) ∈ C.carrier
    rwa [← hpz, e.apply_symm_apply]
  obtain ⟨r, c, d, hr, hcd, hbox⟩ := exists_ball_interval_subset hWopen hxtW
  have hboxA := hbox.trans hWA
  have hBallU : Metric.ball x r ⊆ U := fun y hy => (hboxA (a := (y, t)) ⟨hy, hcd⟩).1
  have hInterval : Ioo c d ⊆ Ioo a b :=
    fun s hs => (hboxA (a := (x, s)) ⟨Metric.mem_ball_self hr, hs⟩).2
  have ht : t ∈ Ioo a b := hInterval hcd
  have hxId : S.DefinableMap (Metric.ball x r) (fun y : Rn m => y) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin m)) (S.definableOpenBall x r)
  have hSlice := S.definable_comp
    (S.definableMap_prodMk hxId (S.definable_const _ t (S.definableOpenBall x r))) hf
    (fun _ hy => ⟨hBallU hy, ht⟩)
  obtain ⟨V, hV, _, hVopen, ⟨y, hy⟩, hcont⟩ := hBelow (S.definableOpenBall x r)
    hSlice Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
  have hyH : (y, t) ∈ H := ⟨⟨hBallU (hV hy), ht⟩,
    ((hcont y hy).continuousAt (hVopen.mem_nhds hy)).continuousWithinAt⟩
  have hyH' : e (y, t) ∈ H' := by
    change e.symm (e (y, t)) ∈ H
    simpa only [e.symm_apply_apply] using hyH
  have hCH : C.carrier ⊆ H' := (hadapt H' (by simp) C hC).resolve_right
    (fun hdis => disjoint_left.mp hdis (hbox ⟨hV hy, hcd⟩) hyH')
  have hboxH : Metric.ball x r ×ˢ Ioo c d ⊆ H := by
    intro q hq
    have h := hCH (hbox hq)
    change e.symm (e q) ∈ H at h
    simpa only [e.symm_apply_apply] using h
  refine ⟨x, r, c, d, hr, hcd.1.trans hcd.2, hboxA,
    continuousOn_of_continuous_monotone_slices ?_ ?_ ?_⟩
  · intro s hs y' hy'
    exact (hboxH (a := (y', s)) ⟨hy', hs⟩).2.mono hBallU
  · intro y' hy'
    exact (hVertical y' (hBallU hy')).1.mono hInterval
  · intro y' hy'
    exact (hVertical y' (hBallU hy')).2.imp (fun h => h.mono hInterval) (fun h => h.mono hInterval)

/-- A definable vertical endpoint bounds a nonempty interval of continuity and
monotonicity immediately to the right of a fixed height. -/
def OMinStructure.HasVerticalEndpoints (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃U : Set (Rn m)⦄ ⦃a b : ℝ⦄ ⦃f : Rn m × ℝ → ℝ⦄,
    S.Definable U → a < b → S.DefinableMap (U ×ˢ Ioo a b) f →
    ∃ endpoint : Rn m → ℝ, S.DefinableMap U endpoint ∧ ∀ x ∈ U, a < endpoint x ∧ endpoint x ≤ b ∧
      ∀ c ∈ Ioo a (endpoint x), ContinuousOn (fun t => f (x, t)) (Ioo a c) ∧
        (MonotoneOn (fun t => f (x, t)) (Ioo a c) ∨ AntitoneOn (fun t => f (x, t)) (Ioo a c))

private theorem definableMap_boxCoordinates_iff (S : OMinStructure) {m : ℕ}
    {B : Set (Rn m × ℝ)} {f : Rn (m + 1) → ℝ} :
    S.DefinableMap B (f ∘ boxCoordinates m) ↔
      S.DefinableMap (encodeSet (Rn m × ℝ) B) f := by
  have hGraph : encodeSet ((Rn m × ℝ) × ℝ) (rawGraph B (f ∘ boxCoordinates m)) =
      encodeSet (Rn (m + 1) × ℝ) (rawGraph (encodeSet (Rn m × ℝ) B) f) := by
    ext z
    let p := splitAtEquiv (m + 1) 1 z
    change (boxCoordinates m).symm p.1 ∈ B ∧
      rn1ToScalar p.2 = f (boxCoordinates m ((boxCoordinates m).symm p.1)) ↔
      (boxCoordinates m).symm p.1 ∈ B ∧ rn1ToScalar p.2 = f p.1
    rw [Homeomorph.apply_symm_apply]
  change S.Definable _ ↔ S.Definable _
  rw [hGraph]
  rfl

/-- The definable vertical endpoints, lower-dimensional open continuity and
ambient cell decomposition imply open-subset continuity in the next dimension. -/
theorem OMinStructure.openSubsetContinuity_step_of_verticalEndpoints (S : OMinStructure)
    [DefinableRealField S] {m : ℕ} (hBelow : S.OpenSubsetContinuity m)
    (hCD : S.HasRecursiveCellDecomposition (m + 1)) (hEndpoints : S.HasVerticalEndpoints m) :
    S.OpenSubsetContinuity (m + 1) := by
  intro A f _ hf hAopen hAne
  obtain ⟨z, hz⟩ := hAne
  let e := boxCoordinates m
  let f' := f ∘ e
  rcases hxy : e.symm z with ⟨x, t⟩
  have hxt : (x, t) ∈ e ⁻¹' A := by
    change e (x, t) ∈ A
    rwa [← hxy, e.apply_symm_apply]
  obtain ⟨r, a, b, hr, hab, hbox⟩ := exists_ball_interval_subset (hAopen.preimage e.continuous) hxt
  let U := Metric.ball x r
  let B := U ×ˢ Ioo a b
  have hU : S.Definable U := S.definableOpenBall x r
  have hB : S.Definable (encodeSet (Rn m × ℝ) B) := S.definable_prod hU (S.definableIoo a b)
  have hBA : encodeSet (Rn m × ℝ) B ⊆ A := by
    intro w hw
    have h := hbox (a := e.symm w) (show e.symm w ∈ B from hw)
    change e (e.symm w) ∈ A at h
    simpa only [e.apply_symm_apply] using h
  have hf' : S.DefinableMap B f' :=
    (definableMap_boxCoordinates_iff S).mpr (S.definable_restrict hBA hB hf)
  obtain ⟨endpoint, hEndpoint, hEndpointBounds⟩ := hEndpoints hU (hab.1.trans hab.2) hf'
  obtain ⟨y, δ, c, _, hδ, hac, hZU, hc⟩ := S.exists_openBall_lowerBound hBelow hU hEndpoint
    Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩ (fun w hw => (hEndpointBounds w hw).1)
  let Z := Metric.ball y δ
  have hZ : S.Definable Z := S.definableOpenBall y δ
  have hcb : c < b := (hc y (Metric.mem_ball_self hδ)).trans_le
    (hEndpointBounds y (hZU (Metric.mem_ball_self hδ))).2.1
  have hZB : Z ×ˢ Ioo a c ⊆ B := fun _ h => ⟨hZU h.1, ⟨h.2.1, h.2.2.trans hcb⟩⟩
  have hfZ : S.DefinableMap (Z ×ˢ Ioo a c) f' :=
    S.definable_restrict hZB (S.definable_prod hZ (S.definableIoo a c)) hf'
  obtain ⟨w, ρ, l, u, hρ, hlu, hsub, hcont⟩ := S.exists_continuous_subbox_of_monotone_slices
    hBelow hCD hZ Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδ⟩ hac hfZ
    (fun q hq => (hEndpointBounds q (hZU hq)).2.2 c ⟨hac, hc q hq⟩)
  let Q := Metric.ball w ρ ×ˢ Ioo l u
  let Q' := encodeSet (Rn m × ℝ) Q
  have hQ'A : Q' ⊆ A := fun _ h => hBA (hZB (hsub h))
  have hQ' : S.Definable Q' := S.definable_prod (S.definableOpenBall w ρ) (S.definableIoo l u)
  have hQopen : IsOpen Q' := (Metric.isOpen_ball.prod isOpen_Ioo).preimage e.symm.continuous
  obtain ⟨v, hv⟩ := nonempty_Ioo.mpr hlu
  have hQne : Q'.Nonempty := ⟨e (w, v), by
    change e.symm (e (w, v)) ∈ Q
    rw [e.symm_apply_apply]
    exact ⟨Metric.mem_ball_self hρ, hv⟩⟩
  refine ⟨Q', hQ'A, hQ', hQopen, hQne, ?_⟩
  exact (hcont.comp e.symm.continuous.continuousOn (fun _ h => h)).congr
    (fun p _ => by simp only [f', Function.comp_apply, e.apply_symm_apply])

end LeanOMIN
