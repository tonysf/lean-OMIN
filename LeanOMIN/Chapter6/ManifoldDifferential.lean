import LeanOMIN.Chapter6.TangentBundleManifold
import LeanOMIN.Ominimal.ProductMaps

open Set Function

namespace LeanOMIN

/-- Intrinsic smoothness in a local free-coordinate chart at each point. -/
def ContDiffOnDefinableManifold (S : OMinStructure) (k d : ℕ) {n : ℕ}
    (A : Set (Rn n)) (f : Rn n → ℝ) : Prop :=
  ∀ x ∈ A, ∃ U : Set (Rn n), x ∈ U ∧ IsOpen U ∧
    ∃ T : SmoothCellChart S k d (A ∩ U), ContDiffOn ℝ k (f ∘ T.param) T.domain

/-- The graph of the bundle differential, expressed as tangent vectors in the
graph of the scalar function. -/
def manifoldDifferentialGraph {n : ℕ} (A : Set (Rn n)) (f : Rn n → ℝ) :
    Set ((Rn n × Rn n) × ℝ) :=
  {p | p.1 ∈ manifoldTangentBundle A ∧
    (Fin.append p.1.1 (scalarToRn1 (f p.1.1)), Fin.append p.1.2 (scalarToRn1 p.2)) ∈
      manifoldTangentBundle (graphCell A (scalarToRn1 ∘ f))}

namespace OMinStructure

private theorem definableMap_append_encoded {S : OMinStructure} {α : Type} [RnEncoding α]
    {m n : ℕ} {D : Set α} {f : α → Rn m} {g : α → Rn n}
    (hf : S.DefinableMap D f) (hg : S.DefinableMap D g) :
    S.DefinableMap D (fun x => Fin.append (f x) (g x)) :=
  S.definableMap_iff_encoded.mpr (definableMap_append
    (S.definableMap_iff_encoded.mp hf) (S.definableMap_iff_encoded.mp hg))

theorem definable_manifoldDifferentialGraph (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable (manifoldDifferentialGraph A f) := by
  let D := manifoldTangentBundle A ×ˢ (univ : Set ℝ)
  have hD : DefinableSetOf S.Definable D :=
    S.definable_prod (S.definable_manifoldTangentBundle hA) S.definable_univ
  have hx : S.DefinableMap D (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb 1)) hD
  have hv : S.DefinableMap D (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb 1)) hD
  have ha : S.DefinableMap D Prod.snd :=
    S.definable_restrict (subset_univ D) hD (S.definableCoordinateEval (Fin.last (n + n)))
  have hxf : S.DefinableMap D (fun p => f p.1.1) :=
    S.definable_comp hx hf (fun _ hp => hp.1.1)
  have hPoint : S.DefinableMap D (fun p => Fin.append p.1.1 (scalarToRn1 (f p.1.1))) :=
    definableMap_append_encoded hx (S.definableMap_scalarToRn1_iff.mpr hxf)
  have hVec : S.DefinableMap D (fun p => Fin.append p.1.2 (scalarToRn1 p.2)) :=
    definableMap_append_encoded hv (S.definableMap_scalarToRn1_iff.mpr ha)
  have hGraph : S.Definable (graphCell A (scalarToRn1 ∘ f)) :=
    S.definableGraphCell (S.definableMap_scalarToRn1_iff.mpr hf)
  have hTangent := S.definable_manifoldTangentBundle hGraph
  simpa only [manifoldDifferentialGraph, D, mem_prod, mem_univ, and_true] using
    S.definable_preimageOn (S.definableMap_prodMk hPoint hVec) hTangent

end OMinStructure

private theorem fderiv_graph_param_apply {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (T : SmoothCellChart S k d A) (hk : 0 < k) {f : Rn n → ℝ}
    (hf : S.DefinableMap A (scalarToRn1 ∘ f))
    (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain)
    {z : Rn d} (hz : z ∈ T.domain) (u : Rn d) :
    fderiv ℝ (T.graph hf (contDiffOn_pi.mpr fun _ => hs)).param z u =
      Fin.append (fderiv ℝ T.param z u) (scalarToRn1 (fderiv ℝ (f ∘ T.param) z u)) := by
  let V := T.graph hf (contDiffOn_pi.mpr fun _ => hs)
  let L : Rn d →L[ℝ] Rn (n + 1) := ContinuousLinearMap.pi fun i =>
    Fin.addCases (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (fderiv ℝ T.param z)) (fun _ => fderiv ℝ (f ∘ T.param) z) i
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk
  have hScalar := ((hs.contDiffAt (T.isOpen_domain.mem_nhds hz)).differentiableAt hk').hasFDerivAt
  have hD : HasFDerivAt V.param L z := by
    apply hasFDerivAt_pi.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt.comp z
        (T.hasFDerivAt_param hk hz)
      convert h using 1
      · funext x
        exact Fin.append_left _ _ j
      · ext w
        simp only [ContinuousLinearMap.comp_apply, Fin.addCases_left,
          ContinuousLinearMap.proj_apply]
    · intro j
      convert hScalar using 1
      · funext x
        exact Fin.append_right _ _ j
      · ext w
        simp only [Fin.addCases_right]
  change fderiv ℝ V.param z u = _
  rw [hD.fderiv]
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [L, ContinuousLinearMap.pi_apply, Fin.addCases_left, Fin.append_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  · intro j
    simp only [L, ContinuousLinearMap.pi_apply, Fin.addCases_right, Fin.append_right, scalarToRn1]

namespace SmoothCellChart

theorem mem_manifoldDifferentialGraph_iff {S : OMinStructure} {k d n : ℕ} {A U : Set (Rn n)}
    (T : SmoothCellChart S k d (A ∩ U)) (hk : 0 < k) (hU : IsOpen U)
    {f : Rn n → ℝ} (hf : S.DefinableMap A f) (hs : ContDiffOn ℝ k (f ∘ T.param) T.domain)
    {x v : Rn n} {a : ℝ} (hp : (x, v) ∈ T.tangentBundle) :
    ((x, v), a) ∈ manifoldDifferentialGraph A f ↔ a = T.tangentDifferential f (x, v) := by
  let g := scalarToRn1 ∘ f
  let b := Fin.append x (g x)
  let w := Fin.append v (scalarToRn1 a)
  let G := graphCell A g
  let O := (fun z : Rn (n + 1) => (splitAtEquiv n 1 z).1) ⁻¹' U
  have hO : IsOpen O := hU.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd 1 i))
  have hOG : G ∩ O = graphCell (A ∩ U) g := by
    ext z
    change (z ∈ graphCell A g ∧ (splitAtEquiv n 1 z).1 ∈ U) ↔ z ∈ graphCell (A ∩ U) g
    simp only [mem_graphCell, mem_inter_iff]
    tauto
  have hbG : b ∈ G := fin_append_mem_graphCell.mpr ⟨hp.1.1, rfl⟩
  have hbO : b ∈ O := by
    change (splitAtEquiv n 1 (Fin.append x (g x))).1 ∈ U
    rw [splitAtEquiv_fin_append]
    exact hp.1.2
  have hb : b ∈ graphCell (A ∩ U) g := fin_append_mem_graphCell.mpr ⟨hp.1, rfl⟩
  have hfR : S.DefinableMap (A ∩ U) f :=
    S.definable_restrict (A := A) (B := A ∩ U) inter_subset_left T.definable_carrier hf
  have hg : S.DefinableMap (A ∩ U) g := S.definableMap_scalarToRn1_iff.mpr hfR
  let V := T.graph hg (contDiffOn_pi.mpr fun _ => hs)
  have hTan : (b, w) ∈ manifoldTangentBundle G ↔ w ∈ V.tangentSpace b := by
    change (b ∈ G ∧ ((b, b), w) ∈ closure (scaledSecants G)) ↔ _
    rw [and_iff_right hbG, ← mem_closure_scaledSecants_inter_iff hO hbO, hOG]
    exact (V.mem_tangentSpace_iff_mem_closure_scaledSecants hk hb).symm
  have hz : T.coord x ∈ T.domain := T.coord_mapsTo hp.1
  have hParam : V.param (T.coord x) = b := by
    change Fin.append (T.param (T.coord x)) (g (T.param (T.coord x))) = b
    rw [T.rightInvOn_coord hp.1]
  have hCoord : V.coord b = T.coord x := by rw [← hParam]; exact V.leftInvOn_coord hz
  have hBaseTan : (x, v) ∈ manifoldTangentBundle A :=
    (T.mem_manifoldTangentBundle_iff hk hU hp.1).2 hp.2
  change ((x, v) ∈ manifoldTangentBundle A ∧ (b, w) ∈ manifoldTangentBundle G) ↔ _
  rw [and_iff_right hBaseTan, hTan]
  change (∃ u : Rn d, fderiv ℝ V.param (V.coord b) u = w) ↔ _
  rw [hCoord]
  simp_rw [show ∀ u, fderiv ℝ V.param (T.coord x) u =
    Fin.append (fderiv ℝ T.param (T.coord x) u) (scalarToRn1 (fderiv ℝ (f ∘ T.param) (T.coord x) u)) from
      fderiv_graph_param_apply T hk hg hs hz]
  have hLeft := T.coordLinearMap_leftInverse_fderiv_param hk hz
  constructor
  · rintro ⟨u, h⟩
    have hPair := congrArg (splitAtEquiv n 1) h
    simp only [w, splitAtEquiv_fin_append] at hPair
    have hV := congrArg Prod.fst hPair
    have hu : u = T.coord v := (hLeft u).symm.trans (congrArg T.coordLinearMap hV)
    have ha := congrArg (rn1ToScalar ∘ Prod.snd) hPair
    simpa only [tangentDifferential, comp_apply, rn1ToScalar_scalarToRn1, hu] using ha.symm
  · intro ha
    obtain ⟨u, hu⟩ := hp.2
    change fderiv ℝ T.param (T.coord x) u = v at hu
    have hModel : u = T.coord v := (hLeft u).symm.trans (congrArg T.coordLinearMap hu)
    change a = fderiv ℝ (f ∘ T.param) (T.coord x) (T.coord v) at ha
    have hValue : fderiv ℝ (f ∘ T.param) (T.coord x) u = a := by rw [hModel, ← ha]
    exact ⟨u, congrArg₂ Fin.append hu (congrArg scalarToRn1 hValue)⟩

end SmoothCellChart

/-- Coste 6.10. A definable intrinsically smooth scalar map has a definable
bundle differential that is smooth of one lower order in tangent charts. -/
theorem OMinStructure.exists_definable_manifoldDifferential (S : OMinStructure) {k d n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hk : 0 < k) (hs : ContDiffOnDefinableManifold S k d A f) :
    ∃ df : Rn n × Rn n → ℝ, S.DefinableMap (manifoldTangentBundle A) df ∧
      ∀ (U : Set (Rn n)) (T : SmoothCellChart S k d (A ∩ U)), IsOpen U →
        ContDiffOn ℝ k (f ∘ T.param) T.domain →
          EqOn df (T.tangentDifferential f) T.tangentBundle ∧
          ∀ r : ℕ, r + 1 ≤ k → ContDiffOn ℝ r (df ∘ T.tangentParam)
            (T.domain ×ˢ (univ : Set (Rn d))) := by
  let M := manifoldTangentBundle A
  have hExists (p : Rn n × Rn n) (hp : p ∈ M) : ∃ a : ℝ, (p, a) ∈ manifoldDifferentialGraph A f := by
    obtain ⟨U, hU, hOpen, T, hSmooth⟩ := hs p.1 hp.1
    have hp' : p ∈ T.tangentBundle := ⟨⟨hp.1, hU⟩,
      (T.mem_manifoldTangentBundle_iff hk hOpen ⟨hp.1, hU⟩).1 hp⟩
    exact ⟨T.tangentDifferential f p,
      (T.mem_manifoldDifferentialGraph_iff hk hOpen hf hSmooth hp').2 rfl⟩
  obtain ⟨df, hdf, hG⟩ := S.definableChoiceOn (A := M)
    (S.definable_manifoldTangentBundle hA) (S.definable_manifoldDifferentialGraph hA hf) hExists
  refine ⟨df, hdf, ?_⟩
  intro U T hOpen hSmooth
  have hEq : EqOn df (T.tangentDifferential f) T.tangentBundle := by
    intro p hp
    have hpM : p ∈ M := (T.mem_manifoldTangentBundle_iff hk hOpen hp.1).2 hp.2
    exact (T.mem_manifoldDifferentialGraph_iff hk hOpen hf hSmooth hp).1 (hG p hpM)
  exact ⟨hEq, fun _ hr => (T.contDiffOn_tangentDifferential_comp_tangentParam hr hSmooth).congr
    (fun p hp => hEq ((T.bijOn_tangentParam hk).mapsTo hp))⟩

end LeanOMIN
