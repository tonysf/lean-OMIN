import LeanOMIN.Chapter6.ManifoldDifferential
import LeanOMIN.Chapter6.ManifoldSmoothExtension

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- Scaled secants whose two endpoints are distinct. -/
def distinctScaledSecants {n : ℕ} (A : Set (Rn n)) : Set ((Rn n × Rn n) × Rn n) :=
  scaledSecants A ∩ {p | p.1.1 ≠ p.1.2}

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

private theorem zero_mem_closure_distinctScaledSecants (T : SmoothCellChart S k d A)
    (hd : 0 < d) {x : Rn n} (hx : x ∈ A) :
    ((x, x), (0 : Rn n)) ∈ closure (distinctScaledSecants A) := by
  let u : Rn d := fun _ => 1
  have hu : u ≠ 0 := by
    intro he
    exact one_ne_zero (congrArg (fun v : Rn d => v ⟨0, hd⟩) he)
  let z := T.coord x
  let η (t : ℝ) := z + t • u
  have hη : Continuous η := continuous_const.add (continuous_id.smul continuous_const)
  have hη₀ : η 0 = z := by simp [η]
  have hηLim : Tendsto η (𝓝[≠] (0 : ℝ)) (𝓝 z) := by
    rw [← hη₀]
    exact hη.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : z ∈ T.domain := T.coord_mapsTo hx
  have hNear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), η t ∈ T.domain :=
    hηLim.eventually (T.isOpen_domain.mem_nhds hz)
  have hParamLim : Tendsto (T.param ∘ η) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← T.rightInvOn_coord hx]
    exact (T.contDiffOn_param.continuousOn z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hηLim, hNear⟩)
  apply mem_closure_of_tendsto
    ((hParamLim.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
  filter_upwards [hNear, self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t ht ht0
  have htNe : t ≠ 0 := ht0
  refine ⟨⟨T.bijOn_param.mapsTo ht, hx, 0, by simp⟩, ?_⟩
  intro he
  have hParamEq : T.param (η t) = T.param z := he.trans (T.rightInvOn_coord hx).symm
  have hEtaEq : η t = z := T.bijOn_param.injOn ht hz hParamEq
  have hZero : t • u = 0 := add_left_cancel (hEtaEq.trans (add_zero z).symm)
  exact (smul_ne_zero htNe hu) hZero

/-- Coste Exercise 6.9 with distinct endpoints, for positive-dimensional
charts. At an isolated point one uses `scaledSecants` to include zero. -/
theorem mem_tangentSpace_iff_mem_closure_distinctScaledSecants
    (T : SmoothCellChart S k d A) (hk : 0 < k) (hd : 0 < d) {x v : Rn n} (hx : x ∈ A) :
    v ∈ T.tangentSpace x ↔ ((x, x), v) ∈ closure (distinctScaledSecants A) := by
  rw [T.mem_tangentSpace_iff_mem_closure_scaledSecants hk hx]
  have hSubset : distinctScaledSecants A ⊆ scaledSecants A := inter_subset_left
  refine ⟨fun h => ?_, fun h => closure_mono hSubset h⟩
  by_cases hv : v = 0
  · rw [hv]
    exact T.zero_mem_closure_distinctScaledSecants hd hx
  let Z := {p : (Rn n × Rn n) × Rn n | p.2 = 0}
  have hZ : IsClosed Z := isClosed_eq continuous_snd continuous_const
  have hSub : scaledSecants A ⊆ distinctScaledSecants A ∪ Z := by
    intro p hp
    by_cases hEq : p.1.1 = p.1.2
    · obtain ⟨c, hc⟩ := hp.2.2
      exact Or.inr (by simpa only [hEq, sub_self, smul_zero] using hc)
    · exact Or.inl ⟨hp, hEq⟩
  have hLim := closure_mono hSub h
  rw [closure_union, hZ.closure_eq] at hLim
  exact hLim.resolve_right hv

/-- A zero-dimensional chart has no secants with distinct endpoints. -/
theorem distinctScaledSecants_eq_empty_of_dim_zero (T : SmoothCellChart S k 0 A) :
    distinctScaledSecants A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h1 := T.rightInvOn_coord hp.1.1
  have h2 := T.rightInvOn_coord hp.1.2.1
  have hEq : T.coord p.1.1 = T.coord p.1.2 := Subsingleton.elim _ _
  exact hp.2 (h1.symm.trans ((congrArg T.param hEq).trans h2))

end SmoothCellChart

/-- The distinct-secants description of the tangent bundle in 6.9 holds
on all positive-dimensional definable smooth manifolds. -/
theorem IsDefinableSmoothManifold.manifoldTangentBundle_eq_of_pos_dim
    {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k) (hd : 0 < d) :
    manifoldTangentBundle A =
      {p | p.1 ∈ A ∧ ((p.1, p.1), p.2) ∈ closure (distinctScaledSecants A)} := by
  ext p
  constructor
  · intro hp
    obtain ⟨U, hU, hOpen, ⟨T⟩⟩ := hM.local_chart p.1 hp.1
    have hpU : p.1 ∈ A ∩ U := ⟨hp.1, hU⟩
    have hTan := (T.mem_manifoldTangentBundle_iff hk hOpen hpU).mp hp
    have hSec := (T.mem_tangentSpace_iff_mem_closure_distinctScaledSecants hk hd hpU).mp hTan
    have hSub : distinctScaledSecants (A ∩ U) ⊆ distinctScaledSecants A :=
      fun _ h => ⟨⟨h.1.1.1, h.1.2.1.1, h.1.2.2⟩, h.2⟩
    exact ⟨hp.1, closure_mono hSub hSec⟩
  · intro hp
    have hSub : distinctScaledSecants A ⊆ scaledSecants A := inter_subset_left
    exact ⟨hp.1, closure_mono hSub hp.2⟩

/-- Coste Exercise 6.10, with the tangent map valued in the full tangent
bundle of the line, represented by the value and the directional derivative. -/
theorem OMinStructure.exists_definable_tangentMap_real (S : OMinStructure) {k d n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hk : 0 < k) (hs : ContDiffOnDefinableManifold S k d A f) :
    ∃ df : Rn n × Rn n → ℝ × ℝ, S.DefinableMap (manifoldTangentBundle A) df ∧
      ∀ (U : Set (Rn n)) (T : SmoothCellChart S k d (A ∩ U)), IsOpen U →
        ContDiffOn ℝ k (f ∘ T.param) T.domain →
          EqOn df (fun p => (f p.1, T.tangentDifferential f p)) T.tangentBundle ∧
          ∀ r : ℕ, r + 1 ≤ k → ContDiffOn ℝ r (df ∘ T.tangentParam)
            (T.domain ×ˢ (univ : Set (Rn d))) := by
  obtain ⟨f', hDef, hCharts⟩ := S.exists_definable_manifoldDifferential hA hf hk hs
  have hFst : S.DefinableMap (manifoldTangentBundle A) Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) (S.definable_manifoldTangentBundle hA)
  have hValue : S.DefinableMap (manifoldTangentBundle A) (fun p => f p.1) :=
    S.definable_comp hFst hf (fun _ hp => hp.1)
  refine ⟨fun p => (f p.1, f' p), S.definableMap_prodMk hValue hDef, ?_⟩
  intro U T hU hSmooth
  obtain ⟨hEq, hDiff⟩ := hCharts U T hU hSmooth
  refine ⟨fun p hp => Prod.ext rfl (hEq hp), fun r hr => ?_⟩
  have hr' : (r : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (Nat.le_of_succ_le hr)
  have hBase : ContDiffOn ℝ r (fun p : Rn d × Rn d => f (T.param p.1))
      (T.domain ×ˢ univ) :=
    (hSmooth.of_le hr').comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact hBase.prodMk (hDiff r hr)

/-- The tangent map is intrinsically smooth on the tangent bundle of the
manifold, with one derivative lost. -/
theorem OMinStructure.exists_definable_tangentMap_real_contDiffOnManifold (S : OMinStructure)
    {k d n : ℕ} {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A)
    (hf : S.DefinableMap A f) (hk : 0 < k) (hs : ContDiffOnDefinableManifold S k d A f) :
    ∃ df : Rn n × Rn n → ℝ × ℝ, S.DefinableMap (manifoldTangentBundle A) df ∧
      (∀ (U : Set (Rn n)) (T : SmoothCellChart S k d (A ∩ U)), IsOpen U →
        EqOn df (fun p => (f p.1, T.tangentDifferential f p)) T.tangentBundle) ∧
      ∀ r : ℕ, r + 1 ≤ k → ContDiffOnManifold S r (d + d)
        (encodeSet (Rn n × Rn n) (manifoldTangentBundle A)) (df ∘ splitAtEquiv n n) := by
  obtain ⟨df, hdf, hCharts⟩ := S.exists_definable_tangentMap_real hA hf hk hs
  have hAll := ContDiffOnManifold.of_locally hs
  refine ⟨df, hdf, fun U T hU => (hCharts U T hU (hAll U hU T)).1, fun r hr => ?_⟩
  apply ContDiffOnManifold.of_locally
  intro y hy
  let dec := splitAtEquiv n n
  have hp : dec y ∈ manifoldTangentBundle A := hy
  obtain ⟨U, hU, hOpen, T, hSmooth⟩ := hs (dec y).1 hp.1
  let V := encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n)))
  have hV : y ∈ V := ⟨hU, mem_univ _⟩
  have hVOpen : IsOpen V := by
    change IsOpen (encodeSet (Rn n × Rn n) (U ×ˢ (univ : Set (Rn n))))
    rw [encodeSet_prod_eq_append_image]
    exact (Fin.appendHomeomorph (X := ℝ) n n).isOpenMap _ (hOpen.prod isOpen_univ)
  refine ⟨V, hV, hVOpen, ?_⟩
  have hLocal : encodeSet (Rn n × Rn n) (manifoldTangentBundle A) ∩ V =
      encodeSet (Rn n × Rn n) T.tangentBundle := by
    change dec ⁻¹' manifoldTangentBundle A ∩ dec ⁻¹' (U ×ˢ (univ : Set (Rn n))) =
      dec ⁻¹' T.tangentBundle
    rw [← preimage_inter, T.manifoldTangentBundle_inter_eq hk hOpen]
  rw [hLocal]
  refine ⟨T.tangentBundleChart hr, ?_⟩
  have hSplit : ContDiff ℝ r (splitAtEquiv d d : Rn (d + d) → Rn d × Rn d) :=
    (contDiff_pi.mpr fun i : Fin d =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) (Fin.castAdd d i)).contDiff).prodMk
      (contDiff_pi.mpr fun i : Fin d =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) (Fin.natAdd d i)).contDiff)
  refine (((hCharts U T hOpen hSmooth).2 r hr).comp hSplit.contDiffOn
    (fun z hz => show splitAtEquiv d d z ∈ T.domain ×ˢ univ from hz)).congr ?_
  intro z _
  change df (dec (Fin.append (T.tangentParam (splitAtEquiv d d z)).1
    (T.tangentParam (splitAtEquiv d d z)).2)) = df (T.tangentParam (splitAtEquiv d d z))
  rw [show dec = splitAtEquiv n n from rfl, splitAtEquiv_fin_append]

end LeanOMIN
