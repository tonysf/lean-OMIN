import LeanOMIN.Chapter6.DefinableSmoothManifold
import LeanOMIN.Chapter6.IntrinsicGradient

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- The tangent and normal conditions specifying the Euclidean projection. -/
def IsManifoldTangentProjection {n : ℕ} (A : Set (Rn n)) (x v w : Rn n) : Prop :=
  (x, w) ∈ manifoldTangentBundle A ∧ (x, v - w) ∈ manifoldNormalBundle A

/-- Euclidean projection onto a definable manifold's tangent space. -/
noncomputable def manifoldTangentProjection {n : ℕ} (A : Set (Rn n)) (x v : Rn n) : Rn n := by
  classical
  exact if h : ∃ w, IsManifoldTangentProjection A x v w then h.choose else 0

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A U : Set (Rn n)}

theorem isManifoldTangentProjection_iff (T : SmoothCellChart S k d (A ∩ U))
    (hk : 0 < k) (hU : IsOpen U) {x : Rn n} (hx : x ∈ A ∩ U) (v w : Rn n) :
    IsManifoldTangentProjection A x v w ↔ T.IsTangentProjection x v w := by
  unfold IsManifoldTangentProjection IsTangentProjection
  rw [T.mem_manifoldTangentBundle_iff hk hU hx, ← T.manifoldNormalBundle_inter_eq hk hU]
  exact and_congr_right (fun _ => ⟨fun h => ⟨h, hx.2, mem_univ _⟩, And.left⟩)

theorem manifoldTangentProjection_eq (T : SmoothCellChart S k d (A ∩ U))
    (hk : 0 < k) (hU : IsOpen U) {x : Rn n} (hx : x ∈ A ∩ U) (v : Rn n) :
    manifoldTangentProjection A x v = T.tangentProjection x v := by
  classical
  have h : ∃ w, IsManifoldTangentProjection A x v w :=
    ⟨T.tangentProjection x v, (T.isManifoldTangentProjection_iff hk hU hx _ _).mpr
      (T.isTangentProjection_tangentProjection hk hx v)⟩
  rw [manifoldTangentProjection, dif_pos h]
  exact T.eq_tangentProjection_of_isTangentProjection hk hx
    ((T.isManifoldTangentProjection_iff hk hU hx _ _).mp h.choose_spec)

end SmoothCellChart

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

theorem isManifoldTangentProjection_iff_eq (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {x : Rn n} (hx : x ∈ A) (v w : Rn n) :
    IsManifoldTangentProjection A x v w ↔ w = manifoldTangentProjection A x v := by
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx
  have hxAU : x ∈ A ∩ U := ⟨hx, hxU⟩
  rw [T.isManifoldTangentProjection_iff hk hU hxAU, T.manifoldTangentProjection_eq hk hU hxAU]
  exact ⟨T.eq_tangentProjection_of_isTangentProjection hk hxAU, fun h => h.symm ▸
    T.isTangentProjection_tangentProjection hk hxAU v⟩

theorem manifoldTangentProjection_eq_zero_iff (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {x : Rn n} (hx : x ∈ A) (v : Rn n) :
    manifoldTangentProjection A x v = 0 ↔ (x, v) ∈ manifoldNormalBundle A := by
  rw [eq_comm, ← hM.isManifoldTangentProjection_iff_eq hk hx]
  have hT : (x, (0 : Rn n)) ∈ manifoldTangentBundle A := by
    obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx
    exact (T.mem_manifoldTangentBundle_iff hk hU ⟨hx, hxU⟩).mpr ((T.tangentSpace x).zero_mem)
  simp only [IsManifoldTangentProjection, hT, true_and, sub_zero]

theorem dotProduct_manifoldTangentProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {x u : Rn n} (hu : (x, u) ∈ manifoldTangentBundle A) (v : Rn n) :
    dotProduct (manifoldTangentProjection A x v) u = dotProduct v u := by
  have hp := (hM.isManifoldTangentProjection_iff_eq hk hu.1 v _).mpr rfl
  have hz := hp.2.2 u hu
  rwa [sub_dotProduct, sub_eq_zero, eq_comm] at hz

/-- A curve differentiable along a set of return times has tangent
velocity at each accumulation time. -/
theorem hasDerivWithinAt_mem_manifoldTangentBundle
    (hM : IsDefinableSmoothManifold S k d A) (hk : 0 < k)
    {γ : ℝ → Rn n} {v : Rn n} {t : ℝ} {s : Set ℝ}
    (hγ : HasDerivWithinAt γ v s t) (hAcc : AccPt t (𝓟 s)) (hx : γ t ∈ A)
    (hLocal : ∀ᶠ u in 𝓝[s] t, γ u ∈ A) : (γ t, v) ∈ manifoldTangentBundle A := by
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart (γ t) hx
  have hUNear : ∀ᶠ u in 𝓝[s] t, γ u ∈ U :=
    hγ.continuousWithinAt.tendsto.eventually (hU.mem_nhds hxU)
  exact (T.mem_manifoldTangentBundle_iff hk hU ⟨hx, hxU⟩).mpr
    (T.hasDerivWithinAt_mem_tangentSpace_of_accPt hk hγ hAcc ⟨hx, hxU⟩ (hLocal.and hUNear))

/-- The Euclidean tangent projection is definable jointly in the point
and in the vector being projected. -/
theorem definableMap_manifoldTangentProjection (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) :
    S.DefinableMap (A ×ˢ (univ : Set (Rn n))) (fun p => manifoldTangentProjection A p.1 p.2) := by
  let D := (univ : Set ((Rn n × Rn n) × Rn n))
  have hD : DefinableSetOf S.Definable D := S.definable_univ
  have hx : S.DefinableMap D (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans (Fin.castAddEmb n)) hD
  have hv : S.DefinableMap D (fun p => p.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans (Fin.castAddEmb n)) hD
  have hw : S.DefinableMap D Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n)) hD
  have hDiff : S.DefinableMap D (fun p => p.1.2 - p.2) := by
    apply OMinStructure.definableMap_of_coordinateRn hD
    exact fun i => OMinStructure.definableMap_sub (S.definableMap_coordinate hv i)
      (S.definableMap_coordinate hw i)
  have hTan := S.definable_preimageOn (S.definableMap_prodMk hx hw)
    (S.definable_manifoldTangentBundle hM.definable_carrier)
  have hNor := S.definable_preimageOn (S.definableMap_prodMk hx hDiff)
    (S.definable_manifoldNormalBundle hM.definable_carrier)
  change S.Definable (encodeSet ((Rn n × Rn n) × Rn n) (rawGraph (A ×ˢ univ)
    (fun p => manifoldTangentProjection A p.1 p.2)))
  convert S.definable_inter hTan hNor using 1
  ext z
  let p := (RnEncoding.equiv (α := (Rn n × Rn n) × Rn n)).symm z
  change (p.1 ∈ A ×ˢ univ ∧ p.2 = manifoldTangentProjection A p.1.1 p.1.2) ↔
    (p ∈ D ∧ (p.1.1, p.2) ∈ manifoldTangentBundle A) ∧
      (p ∈ D ∧ (p.1.1, p.1.2 - p.2) ∈ manifoldNormalBundle A)
  simp only [D, mem_univ, true_and, mem_prod, and_true]
  constructor
  · rintro ⟨hx, h⟩
    exact (hM.isManifoldTangentProjection_iff_eq hk hx _ _).mpr h
  · intro h
    exact ⟨h.1.1, (hM.isManifoldTangentProjection_iff_eq hk h.1.1 _ _).mp h⟩

/-- On a manifold of order `k`, the tangent projection is jointly smooth
up to order `k - 1` in the manifold point and the projected vector. -/
theorem contDiffOn_manifoldTangentProjection (hM : IsDefinableSmoothManifold S k d A)
    {r : ℕ} (hr : r + 1 ≤ k) :
    ContDiffOn ℝ r (fun p : Rn n × Rn n => manifoldTangentProjection A p.1 p.2)
      (A ×ˢ (univ : Set (Rn n))) := by
  have hk : 0 < k := by omega
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨x, v⟩ hx
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx.1
  let V := U ×ˢ (univ : Set (Rn n))
  let W := (A ×ˢ (univ : Set (Rn n))) ∩ V
  let Φ (p : Rn n × Rn n) := (T.coord p.1, p.2)
  have hΦ : ContDiff ℝ r Φ :=
    (T.coordLinearMap.comp (ContinuousLinearMap.fst ℝ (Rn n) (Rn n))).contDiff.prodMk
      (ContinuousLinearMap.snd ℝ (Rn n) (Rn n)).contDiff
  have hMap : MapsTo Φ W (T.domain ×ˢ (univ : Set (Rn n))) :=
    fun _ hy => ⟨T.coord_mapsTo ⟨hy.1.1, hy.2.1⟩, mem_univ _⟩
  refine ⟨V, hU.prod isOpen_univ, ⟨hxU, mem_univ _⟩,
    ((T.contDiffOn_tangentProjection_comp_param hr).comp hΦ.contDiffOn hMap).congr ?_⟩
  intro p hp
  have hxAU : p.1 ∈ A ∩ U := ⟨hp.1.1, hp.2.1⟩
  change manifoldTangentProjection A p.1 p.2 = T.tangentProjection (T.param (T.coord p.1)) p.2
  rw [T.rightInvOn_coord hxAU, T.manifoldTangentProjection_eq hk hU hxAU]

/-- Orthogonal tangent projection is contractive in Euclidean squared length. -/
theorem dotProduct_self_manifoldTangentProjection_le (hM : IsDefinableSmoothManifold S k d A)
    (hk : 0 < k) {x : Rn n} (hx : x ∈ A) (v : Rn n) :
    dotProduct (manifoldTangentProjection A x v) (manifoldTangentProjection A x v) ≤ dotProduct v v := by
  let w := manifoldTangentProjection A x v
  have hw := (hM.isManifoldTangentProjection_iff_eq hk hx v w).mpr rfl
  have he := hw.2.2 w hw.1
  rw [sub_dotProduct, sub_eq_zero] at he
  have hN := dotProduct_self_nonnegative (v - w)
  simp only [sub_dotProduct, dotProduct_sub] at hN
  rw [dotProduct_comm w v, he] at hN
  linarith

end IsDefinableSmoothManifold

end LeanOMIN
