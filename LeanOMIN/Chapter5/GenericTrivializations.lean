import LeanOMIN.Chapter5.HardtReduction
import LeanOMIN.Chapter5.GenericFiberCompactness

/-!
# Trivializations over real parameters and at a type

A real compatible trivialization over a large base induces a compatible
homeomorphism with its constant model in the generic fiber.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableType

variable {S : OMinStructure} {m n : ℕ}

theorem fiber_prod_eq_extend_of_large (p : DefinableType S m) {C : Set (Rn m)}
    (hC : p.large C) (A : Set (Rn n)) : p.fiber (C ×ˢ A) = p.extend A := by
  have he : C ×ˢ A = restrictFamily ((univ : Set (Rn m)) ×ˢ A) C := by
    ext q
    simp only [restrictFamily, mem_prod, mem_univ, true_and, mem_setOf_eq]
  rw [he]
  exact p.fiber_restrictFamily_eq hC _

end DefinableType

namespace DefinableFamilyTrivialization

open DefinableFamilyMap DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {ι : Type*} {X : Set (Rn m × Rn n)}
  {Y : ι → Set (Rn m × Rn n)} {C : Set (Rn m)}

/-- The inverse of a trivialization also preserves the parameter. -/
theorem inverse_preserves_base (T : DefinableFamilyTrivialization S X Y C) {q : Rn m × Rn n}
    (hq : q ∈ restrictFamily X C) : (T.homeomorph.inverse q).1 = q.1 := by
  have he := T.preserves_base _ (T.homeomorph.maps_inverse hq)
  rw [T.homeomorph.invOn.2 hq] at he
  exact he.symm

/-- Regard the forward map of a trivialization as a definable family map. -/
def forwardFamily (T : DefinableFamilyTrivialization S X Y C) :
    DefinableFamilyMap S (C ×ˢ T.model) (restrictFamily X C) where
  toFun := Prod.snd ∘ T.homeomorph.forward
  definable_domain := T.homeomorph.definable_source
  definable_toFun := S.definable_comp T.homeomorph.definable_forward
    (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  mapsInto := fun q hq => by
    have h := T.homeomorph.maps_forward hq
    have he : (q.1, (T.homeomorph.forward q).2) = T.homeomorph.forward q :=
      Prod.ext (T.preserves_base q hq).symm rfl
    exact he.symm ▸ h

/-- Regard the inverse map of a trivialization as a definable family map. -/
def inverseFamily (T : DefinableFamilyTrivialization S X Y C) :
    DefinableFamilyMap S (restrictFamily X C) (C ×ˢ T.model) where
  toFun := Prod.snd ∘ T.homeomorph.inverse
  definable_domain := T.homeomorph.definable_target
  definable_toFun := S.definable_comp T.homeomorph.definable_inverse
    (S.definableMap_prod_snd (Rn m) (Rn n)) (mapsTo_univ _ _)
  mapsInto := fun q hq => by
    have h := T.homeomorph.maps_inverse hq
    have he : (q.1, (T.homeomorph.inverse q).2) = T.homeomorph.inverse q :=
      Prod.ext (T.inverse_preserves_base hq).symm rfl
    exact he.symm ▸ h

/-- On each parameter of a trivialization, the forward map is a bijection
from the constant model to the original real fiber. -/
theorem bijOn_forwardSlice (T : DefinableFamilyTrivialization S X Y C) {t : Rn m} (ht : t ∈ C) :
    BijOn (fun u => T.forwardFamily.toFun (t, u)) T.model {u | (t, u) ∈ X} := by
  refine ⟨fun u hu => (T.forwardFamily.mapsInto (t, u) ⟨ht, hu⟩).2, ?_, ?_⟩
  · intro u hu v hv he
    have hU := T.preserves_base (t, u) ⟨ht, hu⟩
    have hV := T.preserves_base (t, v) ⟨ht, hv⟩
    have heq : T.homeomorph.forward (t, u) = T.homeomorph.forward (t, v) := Prod.ext (hU.trans hV.symm) he
    exact congrArg Prod.snd (T.homeomorph.bijOn.injOn ⟨ht, hu⟩ ⟨ht, hv⟩ heq)
  · intro z hz
    obtain ⟨q, hq, he⟩ := T.homeomorph.bijOn.surjOn (show (t, z) ∈ restrictFamily X C from ⟨ht, hz⟩)
    have hEq : q.1 = t := (T.preserves_base q hq).symm.trans (congrArg Prod.fst he)
    refine ⟨q.2, hq.2, ?_⟩
    change (T.homeomorph.forward (t, q.2)).2 = z
    rw [← hEq, Prod.mk.eta, he]

/-- A trivialization of a compact real fiber has a compact constant model. -/
theorem isCompact_model_of_isCompact_fiber (T : DefinableFamilyTrivialization S X Y C)
    {t : Rn m} (ht : t ∈ C) (hCompact : IsCompact {u | (t, u) ∈ X}) : IsCompact T.model := by
  let F (u : Rn n) := (T.homeomorph.inverse (t, u)).2
  have hCont : ContinuousOn F {u | (t, u) ∈ X} :=
    T.homeomorph.continuous_inverse.snd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => ⟨ht, hu⟩)
  have he : F '' {u | (t, u) ∈ X} = T.model := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (T.homeomorph.maps_inverse ⟨ht, hu⟩).2
    · intro hx
      let q := T.homeomorph.forward (t, x)
      have hq := T.homeomorph.maps_forward (show (t, x) ∈ C ×ˢ T.model from ⟨ht, hx⟩)
      have hBase : q.1 = t := T.preserves_base _ ⟨ht, hx⟩
      have hEq : (t, q.2) = q := Prod.ext hBase.symm rfl
      have hIn : (t, q.2) ∈ X := hEq.symm ▸ hq.2
      refine ⟨q.2, hIn, ?_⟩
      change (T.homeomorph.inverse (t, q.2)).2 = x
      rw [hEq, show T.homeomorph.inverse q = (t, x) from T.homeomorph.invOn.1 ⟨ht, hx⟩]
  rw [← he]
  exact hCompact.image_of_continuousOn hCont

/-- A real trivialization over a large base induces a compatible generic homeomorphism. -/
theorem exists_genericHomeomorph [DefinableRealField S]
    (T : DefinableFamilyTrivialization S X Y C) (p : DefinableType S m) (hC : p.large C) :
    ∃ (Γ : Set (Rn m × Rn (n + n))), DefinableSetOf S.Definable Γ ∧
      ∃ (H : p.extend T.model ≃ₜ p.fiber X), p.IsGenericGraph Γ H ∧
        ∀ i (x : p.extend T.model), (H x).val ∈ p.fiber (Y i) ↔ x.val ∈ p.extend (T.modelParts i) := by
  let f := T.forwardFamily
  let g := T.inverseFamily
  let l := p.toFilter
  have hF : Continuous (f.genericMap l) := (f.genericMap_continuous_iff_eventually).mpr
    (Eventually.of_forall fun _ => T.homeomorph.continuous_forward.snd.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => hu))
  have hG : Continuous (g.genericMap l) := (g.genericMap_continuous_iff_eventually).mpr
    (Eventually.of_forall fun _ => T.homeomorph.continuous_inverse.snd.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => hu))
  have hL : (g.comp f).genericMap l = (identityMap f.definable_domain).genericMap l := by
    apply (genericMap_eq_iff_eventually_eq _ _).mpr
    exact Eventually.of_forall fun t u hu => by
      change (T.homeomorph.inverse (t, (T.homeomorph.forward (t, u)).2)).2 = u
      have he : (t, (T.homeomorph.forward (t, u)).2) = T.homeomorph.forward (t, u) :=
        Prod.ext (T.preserves_base _ hu).symm rfl
      rw [he, T.homeomorph.invOn.1 hu]
  have hR : (f.comp g).genericMap l = (identityMap g.definable_domain).genericMap l := by
    apply (genericMap_eq_iff_eventually_eq _ _).mpr
    exact Eventually.of_forall fun t v hv => by
      change (T.homeomorph.forward (t, (T.homeomorph.inverse (t, v)).2)).2 = v
      have he : (t, (T.homeomorph.inverse (t, v)).2) = T.homeomorph.inverse (t, v) :=
        Prod.ext (T.inverse_preserves_base hv).symm rfl
      rw [he, T.homeomorph.invOn.2 hv]
  rw [genericMap_comp, genericMap_identityMap] at hL hR
  let E : p.fiber (C ×ˢ T.model) ≃ₜ p.fiber (restrictFamily X C) := {
    toFun := f.genericMap l
    invFun := g.genericMap l
    left_inv := fun u => congrFun hL u
    right_inv := fun v => congrFun hR v
    continuous_toFun := hF
    continuous_invFun := hG }
  let U := Homeomorph.setCongr (p.fiber_prod_eq_extend_of_large hC T.model)
  let V := Homeomorph.setCongr (p.fiber_restrictFamily_eq hC X)
  let H : p.extend T.model ≃ₜ p.fiber X := U.symm.trans (E.trans V)
  have hEval (x : p.fiber (C ×ˢ T.model)) : (H (U x)).val = (f.genericMap l x).val := by
    simp only [H, Homeomorph.trans_apply, U.symm_apply_apply]
    rfl
  refine ⟨f.graph, f.definable_graph, H, ?_, ?_⟩
  · intro u v
    constructor
    · intro hv
      have hu := (f.mem_domain_iff_exists (l := l) u).mpr ⟨v, hv⟩
      let x : p.fiber (C ×ˢ T.model) := ⟨u, hu⟩
      have hExt : u ∈ p.extend T.model := (p.fiber_prod_eq_extend_of_large hC T.model) ▸ hu
      exact ⟨hExt, (hEval x).trans ((f.genericMap_eq_iff_mem_graph x v).mpr hv)⟩
    · rintro ⟨hu, hv⟩
      have hDom : u ∈ p.fiber (C ×ˢ T.model) := (p.fiber_prod_eq_extend_of_large hC T.model).symm ▸ hu
      let x : p.fiber (C ×ˢ T.model) := ⟨u, hDom⟩
      exact (f.genericMap_eq_iff_mem_graph x v).mp ((hEval x).symm.trans hv)
  · intro i x
    obtain ⟨z, rfl⟩ := U.surjective x
    rw [hEval]
    have he : f.preimageFamily (Y i) = C ×ˢ T.modelParts i := by
      ext q
      constructor
      · rintro ⟨hq, hOut⟩
        have hSame : (q.1, f.toFun q) = T.homeomorph.forward q := Prod.ext (T.preserves_base _ hq).symm rfl
        exact ⟨hq.1, (T.compatible i q hq).mp (hSame ▸ hOut)⟩
      · intro hq
        have hDom : q ∈ C ×ˢ T.model := ⟨hq.1, T.modelParts_subset i hq.2⟩
        have hSame : (q.1, f.toFun q) = T.homeomorph.forward q := Prod.ext (T.preserves_base _ hDom).symm rfl
        exact ⟨hDom, hSame.symm ▸ (T.compatible i q hDom).mpr hq.2⟩
    rw [show (U z).val ∈ p.extend (T.modelParts i) ↔ z.val ∈ p.fiber (f.preimageFamily (Y i)) by
      change z.val ∈ p.extend (T.modelParts i) ↔ z.val ∈ p.fiber (f.preimageFamily (Y i))
      rw [he, p.fiber_prod_eq_extend_of_large hC (T.modelParts i)]]
    exact ⟨fun hz => (f.mem_genericFiber_preimageFamily_iff _ _).mpr ⟨z.property, hz⟩,
      fun hz => ((f.mem_genericFiber_preimageFamily_iff _ _).mp hz).choose_spec⟩

end DefinableFamilyTrivialization

end LeanOMIN
