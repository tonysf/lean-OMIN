import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Chapter3.DefinableConnectedness
import LeanOMIN.Ominimal.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded

open Set Function Filter
open scoped Topology

namespace LeanOMIN

private theorem eq_of_mem_graphClosure {X : Type*} [TopologicalSpace X]
    {A : Set X} {f : X → ℝ} {F : Set (X × ℝ)} (hF : IsClosed F)
    (hFinite : ∀ x ∈ closure A, {r : ℝ | (x, r) ∈ F}.Finite)
    (hf : ContinuousOn f A) (hGraph : rawGraph A f ⊆ F)
    (hLocal : ∀ x ∈ closure A, ∀ U ∈ 𝓝 x,
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ A))
    {x : X} (hx : x ∈ closure A) {a b : ℝ}
    (ha : (x, a) ∈ closure (rawGraph A f)) (hb : (x, b) ∈ closure (rawGraph A f)) :
    a = b := by
  have hOrder {a b : ℝ} (ha : (x, a) ∈ closure (rawGraph A f))
      (hb : (x, b) ∈ closure (rawGraph A f)) : ¬ a < b := by
    intro hab
    obtain ⟨c, hcI, hcF⟩ := ((Ioo_infinite hab).diff (hFinite x hx)).nonempty
    obtain ⟨U, J, hU, _, hxU, hcJ, hUJ⟩ := isOpen_prod_iff.mp hF.isOpen_compl x c hcF
    obtain ⟨V, hVN, hVU, hConn⟩ := hLocal x hx U (hU.mem_nhds hxU)
    have hBelow := mem_closure_iff_nhds.mp ha (V ×ˢ Iio c)
      (prod_mem_nhds hVN (isOpen_Iio.mem_nhds hcI.1))
    have hAbove := mem_closure_iff_nhds.mp hb (V ×ˢ Ioi c)
      (prod_mem_nhds hVN (isOpen_Ioi.mem_nhds hcI.2))
    obtain ⟨⟨u, r⟩, hu, hur⟩ := hBelow
    obtain ⟨⟨v, s⟩, hv, hvs⟩ := hAbove
    have huLt : f u < c := by rw [← hur.2]; exact hu.2
    have hvGt : c < f v := by rw [← hvs.2]; exact hv.2
    obtain ⟨z, hz, hzEq⟩ := hConn.intermediate_value
      (a := u) (b := v) (f := f) ⟨hu.1, hur.1⟩ ⟨hv.1, hvs.1⟩
      (hf.mono inter_subset_right) (show c ∈ Icc (f u) (f v) from ⟨huLt.le, hvGt.le⟩)
    exact (hUJ (mk_mem_prod (hVU hz.1) hcJ)) (hGraph ⟨hz.2, hzEq.symm⟩)
  exact le_antisymm (not_lt.mp (hOrder hb ha)) (not_lt.mp (hOrder ha hb))

/-- A continuous real-valued map with graph in a compact set of finite fibers
extends to the closure of its domain if the domain has preconnected intersections
with arbitrarily small neighborhoods of each closure point. The graph of the
extension is the closure of the original graph. -/
theorem exists_continuousOn_extension_of_compact_finiteFibers {X : Type*}
    [TopologicalSpace X] [T2Space X] {A : Set X} {f : X → ℝ} {F : Set (X × ℝ)}
    (hF : IsCompact F) (hFinite : ∀ x ∈ closure A, {r : ℝ | (x, r) ∈ F}.Finite)
    (hf : ContinuousOn f A) (hGraph : rawGraph A f ⊆ F)
    (hLocal : ∀ x ∈ closure A, ∀ U ∈ 𝓝 x,
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ A)) :
    ∃ g : X → ℝ, ContinuousOn g (closure A) ∧ EqOn g f A ∧
      rawGraph (closure A) g = closure (rawGraph A f) := by
  classical
  let G := closure (rawGraph A f)
  have hG : IsCompact G := hF.closure_of_subset hGraph
  have hProjGraph : Prod.fst '' rawGraph A f = A := by
    ext x
    constructor
    · rintro ⟨⟨y, r⟩, hy, rfl⟩
      exact hy.1
    · intro hx
      exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩
  have hProj : Prod.fst '' G = closure A := by
    apply subset_antisymm
    · simpa only [G, hProjGraph] using
        (image_closure_subset_closure_image continuous_fst (s := rawGraph A f))
    · exact closure_minimal
        (hProjGraph ▸ image_mono (subset_closure : rawGraph A f ⊆ G))
        (hG.image continuous_fst).isClosed
  have hBase {p : X × ℝ} (hp : p ∈ G) : p.1 ∈ closure A :=
    hProj ▸ mem_image_of_mem Prod.fst hp
  have hUnique {x : X} (hx : x ∈ closure A) {a b : ℝ} (ha : (x, a) ∈ G) (hb : (x, b) ∈ G) :
      a = b := eq_of_mem_graphClosure hF.isClosed hFinite hf hGraph hLocal hx ha hb
  let π (p : G) : closure A := ⟨p.val.1, hBase p.property⟩
  have hπCont : Continuous π := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hπInj : Injective π := by
    intro p q hpq
    have h1 : p.val.1 = q.val.1 := congrArg Subtype.val hpq
    have hp : (p.val.1, p.val.2) ∈ G := p.property
    have hq : (p.val.1, q.val.2) ∈ G := h1.symm ▸ q.property
    exact Subtype.ext (Prod.ext h1 (hUnique (hBase p.property) hp hq))
  have hπSurj : Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp, hp₁⟩ : x ∈ Prod.fst '' G := hProj.symm ▸ hx
    exact ⟨⟨p, hp⟩, Subtype.ext hp₁⟩
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let e : G ≃ₜ closure A := IsHomeomorph.homeomorph π
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hπCont, hπInj, hπSurj⟩)
  let g (x : X) := if hx : x ∈ closure A then (e.symm ⟨x, hx⟩).val.2 else 0
  have hMem (x : X) (hx : x ∈ closure A) : (x, g x) ∈ G := by
    let p := e.symm ⟨x, hx⟩
    have hp : p.val.1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hp₂ : p.val.2 = g x := by simp only [p, g, dif_pos hx]
    have hEq : p.val = (x, g x) := Prod.ext hp hp₂
    exact hEq ▸ p.property
  refine ⟨g, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    convert (continuous_snd.comp continuous_subtype_val).comp e.symm.continuous using 1
    funext x
    simp only [Set.restrict, g, dif_pos x.property, Function.comp_apply]
  · intro x hx
    have hx' := subset_closure hx
    exact hUnique hx' (hMem x hx') (subset_closure ⟨hx, rfl⟩)
  · ext ⟨x, r⟩
    constructor
    · rintro ⟨hx, hr⟩
      change r = g x at hr
      rw [hr]
      exact hMem x hx
    · intro hp
      have hx : x ∈ closure A := hBase hp
      exact ⟨hx, hUnique hx hp (hMem x hx)⟩

private def realRn1Homeomorph : ℝ ≃ₜ Rn 1 where
  toEquiv := realEquivRn1
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

private def appendRealHomeomorph (n : ℕ) : Rn n × ℝ ≃ₜ Rn (n + 1) :=
  (Homeomorph.prodCongr (Homeomorph.refl _) realRn1Homeomorph).trans
    (Fin.appendHomeomorph (X := ℝ) n 1)

private theorem encodeSet_eq_image_appendRealHomeomorph {n : ℕ} (T : Set (Rn n × ℝ)) :
    encodeSet (Rn n × ℝ) T = appendRealHomeomorph n '' T := by
  have he : (appendRealHomeomorph n).toEquiv = RnEncoding.equiv (α := Rn n × ℝ) := by
    apply Equiv.ext
    rintro ⟨x, t⟩
    change Fin.append x (scalarToRn1 t) = (splitAtEquiv n 1).symm (x, scalarToRn1 t)
    exact (splitAtEquiv_symm_apply _ _).symm
  rw [encodeSet, ← he]
  exact ((appendRealHomeomorph n).image_eq_preimage_symm T).symm

/-- The Euclidean encoding of a product with a real factor commutes with closure. -/
theorem closure_encodeSet_rn_prod_real {n : ℕ} (T : Set (Rn n × ℝ)) :
    closure (encodeSet (Rn n × ℝ) T) = encodeSet (Rn n × ℝ) (closure T) := by
  simp only [encodeSet_eq_image_appendRealHomeomorph, Homeomorph.image_closure]

/-- Coste's Proposition 4.3. A continuous definable map with graph in a closed
bounded finite-fiber set extends definably and continuously to the closure of
its domain when small definably connected intersections form neighborhood bases
at the closure points. -/
theorem OMinStructure.exists_continuous_definable_extension_of_finiteFibers (S : OMinStructure)
    {n : ℕ} {A : Set (Rn n)} {F : Set (Rn (n + 1))} {f : Rn n → ℝ}
    (hClosed : IsClosed F) (hBounded : Bornology.IsBounded F)
    (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (hf : S.DefinableMap A f) (hCont : ContinuousOn f A)
    (hGraph : ∀ x ∈ A, Fin.append x (scalarToRn1 (f x)) ∈ F)
    (hLocal : ∀ x ∈ closure A, ∀ U ∈ 𝓝 x,
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ S.Definable (V ∩ A) ∧ S.DefinablyPreconnected (V ∩ A)) :
    ∃ g : Rn n → ℝ, S.DefinableMap (closure A) g ∧ ContinuousOn g (closure A) ∧ EqOn g f A ∧
      encodeSet (Rn n × ℝ) (rawGraph (closure A) g) =
        closure (encodeSet (Rn n × ℝ) (rawGraph A f)) := by
  let e := appendRealHomeomorph n
  let K := e ⁻¹' F
  have hK : IsCompact K := by
    change IsCompact (e ⁻¹' F)
    have he : e.symm '' F = e ⁻¹' F := by
      simpa only [Homeomorph.symm_symm] using e.symm.image_eq_preimage_symm F
    rw [← he]
    exact (Metric.isCompact_of_isClosed_isBounded hClosed hBounded).image e.symm.continuous
  have hKFinite (x : Rn n) : {r : ℝ | (x, r) ∈ K}.Finite := by
    change (scalarToRn1 ⁻¹' coordinateFiber x F).Finite
    exact (hFinite x).preimage realEquivRn1.injective.injOn
  have hRawGraph : rawGraph A f ⊆ K := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    change Fin.append x (scalarToRn1 r) ∈ F
    change r = f x at hr
    rw [hr]
    exact hGraph x hx
  have hPreconnected (x : Rn n) (hx : x ∈ closure A) (U : Set (Rn n)) (hU : U ∈ 𝓝 x) :
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ A) := by
    obtain ⟨V, hVN, hVU, hVDef, hVConn⟩ := hLocal x hx U hU
    exact ⟨V, hVN, hVU, (S.isPreconnected_iff_definablyPreconnected hVDef).mpr hVConn⟩
  obtain ⟨g, hg, heq, hClosure⟩ := exists_continuousOn_extension_of_compact_finiteFibers
    hK (fun x _ => hKFinite x) hCont hRawGraph hPreconnected
  have hEncoded : encodeSet (Rn n × ℝ) (rawGraph (closure A) g) =
      closure (encodeSet (Rn n × ℝ) (rawGraph A f)) := by
    simp only [encodeSet_eq_image_appendRealHomeomorph, hClosure, Homeomorph.image_closure]
  refine ⟨g, ?_, hg, heq, hEncoded⟩
  change S.Definable (encodeSet (Rn n × ℝ) (rawGraph (closure A) g))
  rw [hEncoded]
  exact S.definableClosure hf

/-- Convex definable domains satisfy the connected-neighborhood condition in Coste 4.3. -/
theorem OMinStructure.exists_continuous_definable_extension_of_finiteFibers_of_convex
    (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} {F : Set (Rn (n + 1))} {f : Rn n → ℝ}
    (hA : S.Definable A) (hConvex : Convex ℝ A)
    (hClosed : IsClosed F) (hBounded : Bornology.IsBounded F)
    (hFinite : ∀ x, (coordinateFiber x F).Finite)
    (hf : S.DefinableMap A f) (hCont : ContinuousOn f A)
    (hGraph : ∀ x ∈ A, Fin.append x (scalarToRn1 (f x)) ∈ F) :
    ∃ g : Rn n → ℝ, S.DefinableMap (closure A) g ∧ ContinuousOn g (closure A) ∧ EqOn g f A ∧
      encodeSet (Rn n × ℝ) (rawGraph (closure A) g) =
        closure (encodeSet (Rn n × ℝ) (rawGraph A f)) := by
  apply S.exists_continuous_definable_extension_of_finiteFibers hClosed hBounded hFinite hf hCont hGraph
  intro x _ U hU
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
  have hDef := S.definable_inter (S.definableOpenBall x r) hA
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hBall, hDef, ?_⟩
  exact (S.isPreconnected_iff_definablyPreconnected hDef).mp ((convex_ball x r).inter hConvex).isPreconnected

end LeanOMIN
