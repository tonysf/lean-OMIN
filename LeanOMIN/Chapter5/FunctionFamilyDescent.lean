import LeanOMIN.Chapter5.FunctionFamilyTriviality

/-!
# Descent of the function trivialization diagram

The two generic homeomorphisms descend together. The equality between
the maps in the diagram and all compatibility conditions hold on a
common large set of parameters.
-/

open Set Filter Function
open scoped LeanOMIN.DefinableGerm

namespace LeanOMIN

namespace DefinableFamilyMap

variable {S : OMinStructure} {m n k : ℕ} {A : Set (Rn m × Rn n)} {B : Set (Rn m × Rn k)}

/-- Convert homeomorphisms given by definable forward and inverse families
into the library's homeomorphism of definable sets. -/
def toDefinableHomeomorph (f : DefinableFamilyMap S A B) (g : DefinableFamilyMap S B A)
    (e : A ≃ₜ B) (hf : ∀ a, (e a).val = (a.val.1, f.toFun a.val))
    (hg : ∀ b, (e.symm b).val = (b.val.1, g.toFun b.val)) : DefinableHomeomorph S A B where
  forward a := (a.1, f.toFun a)
  inverse b := (b.1, g.toFun b)
  maps_forward := f.mapsInto
  maps_inverse := g.mapsInto
  invOn := ⟨fun a ha => by
    have h := congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
    rw [hg, hf] at h
    exact h, fun b hb => by
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
      rw [hf, hg] at h
      exact h⟩
  definable_forward := S.definableMap_prodMk
    (S.definable_restrict (subset_univ A) f.definable_domain (S.definableMap_prod_fst _ _)) f.definable_toFun
  definable_inverse := S.definableMap_prodMk
    (S.definable_restrict (subset_univ B) g.definable_domain (S.definableMap_prod_fst _ _)) g.definable_toFun
  continuous_forward := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.continuous).congr hf
  continuous_inverse := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr hg

end DefinableFamilyMap

namespace DefinableType

open DefinableGerm DefinableFamilyMap

variable {S : OMinStructure} {m n : ℕ} {ι : Type*}
variable {X : Set (Rn m × Rn n)} {Y : ι → Set (Rn m × Rn n)}
variable {f : DefinableFamilyMap S X (FullLineFamily m)}

/-- A generic model of a function family with a constant real domain and
model function, with separate conjugacies on the domain and target line. -/
def HasGenericFunctionModel [DefinableRealField S] (p : DefinableType S m)
    (f : DefinableFamilyMap S X (FullLineFamily m)) (Y : ι → Set (Rn m × Rn n)) : Prop :=
  ∃ (F : Set (Rn n)) (hF : S.Definable F) (G : ι → Set (Rn n)),
    (∀ i, S.Definable (G i)) ∧ (∀ i, G i ⊆ F) ∧
    ∃ (g : Rn n → Rn 1) (hg : S.DefinableMap F g)
      (H : p.extend F ≃ₜ p.fiber X) (L : p.fiber (FullLineFamily m) ≃ₜ p.fiber (FullLineFamily m))
      (Γ : Set (Rn m × Rn (n + n))) (Λ : Set (Rn m × Rn (1 + 1))),
      DefinableSetOf S.Definable Γ ∧ DefinableSetOf S.Definable Λ ∧
      p.IsGenericGraph Γ H ∧ p.IsGenericGraph Λ L ∧
      (∀ i (u : p.extend F), (H u).val ∈ p.fiber (Y i) ↔ u.val ∈ p.extend (G i)) ∧
      ∀ u : p.extend F, f.genericMap p.toFilter (H u) =
        L ((constantToLine m hF hg).genericMap p.toFilter u)

/-- The generic commuting diagram in Coste 5.24 descends to a compatible
definable trivialization of the function on a large base. -/
theorem exists_functionTrivialization_of_generic_model [DefinableRealField S] [Finite ι]
    (p : DefinableType S m) (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hModel : p.HasGenericFunctionModel f Y) :
    ∃ C, p.large C ∧ Nonempty (DefinableFunctionTrivialization S f Y C) := by
  obtain ⟨F, hF, G, hG, hGF, g, hg, H, L, Γ, Λ, hΓ, hΛ, hH, hL, hComp, hDiag⟩ := hModel
  let M := (univ : Set (Rn m)) ×ˢ F
  let U := FullLineFamily m
  let model := constantToLine m hF hg
  have hM : DefinableSetOf S.Definable M := model.definable_domain
  have hU : DefinableSetOf S.Definable U := S.definable_univ
  have hX := f.definable_domain
  obtain ⟨A, hA, rho, rhoInv, hRho, _, eA, hAForward, hAInverse⟩ :=
    p.exists_familyHomeomorph_of_genericGraph hΓ hM hX H hH
  obtain ⟨B, hB, lam, lamInv, hLam, _, eB, hBForward, hBInverse⟩ :=
    p.exists_familyHomeomorph_of_genericGraph hΛ hU hU L hL
  let W := A ∩ B
  have hW : p.large W := p.large_inter hA hB
  have hWDef := p.large_definable hW
  let rhoW := rho.onSmallerBase hM hWDef inter_subset_left
  let lamW := lam.onSmallerBase hU hWDef inter_subset_right
  let fW := f.restrictBase hWDef
  let gW := model.restrictBase hWDef
  have hRhoW : p.fiber rhoW.graph = p.fiber Γ :=
    (rho.fiber_graph_onSmallerBase_eq p hM hW inter_subset_left).trans hRho
  have hLamW : p.fiber lamW.graph = p.fiber Λ :=
    (lam.fiber_graph_onSmallerBase_eq p hU hW inter_subset_right).trans hLam
  let cM := Homeomorph.setCongr (p.fiber_restrictFamily_eq hW M)
  let cX := Homeomorph.setCongr (p.fiber_restrictFamily_eq hW X)
  let cU := Homeomorph.setCongr (p.fiber_restrictFamily_eq hW U)
  have hGeneric : (fW.comp rhoW).genericMap p.toFilter = (lamW.comp gW).genericMap p.toFilter := by
    rw [DefinableFamilyMap.genericMap_comp, DefinableFamilyMap.genericMap_comp]
    funext u
    apply Subtype.ext
    change (fW.genericMap p.toFilter (rhoW.genericMap p.toFilter u)).val =
      (lamW.genericMap p.toFilter (gW.genericMap p.toFilter u)).val
    have hρ : cX (rhoW.genericMap p.toFilter u) = H (cM u) :=
      Subtype.ext (hH.genericMap_eq hW rhoW hRhoW u)
    have hg' : cU (gW.genericMap p.toFilter u) = model.genericMap p.toFilter (cM u) :=
      Subtype.ext (model.genericMap_restrictBase_val p hW u)
    have hf' := f.genericMap_restrictBase_val p hW (rhoW.genericMap p.toFilter u)
    have hLamValue := hL.genericMap_eq hW lamW hLamW (gW.genericMap p.toFilter u)
    change (fW.genericMap p.toFilter (rhoW.genericMap p.toFilter u)).val =
      (f.genericMap p.toFilter (cX (rhoW.genericMap p.toFilter u))).val at hf'
    change (lamW.genericMap p.toFilter (gW.genericMap p.toFilter u)).val =
      (L (cU (gW.genericMap p.toFilter u))).val at hLamValue
    rw [hf', hLamValue, hρ, hg']
    exact congrArg Subtype.val (hDiag (cM u))
  have hDiagram := (genericMap_eq_iff_eventually_eq (fW.comp rhoW) (lamW.comp gW)).mp hGeneric
  let MPart (i : ι) := (univ : Set (Rn m)) ×ˢ G i
  have hParts (i : ι) : DefinableSetOf S.Definable (MPart i) :=
    S.definable_prod S.definable_univ (hG i)
  have hFiberPart (i : ι) :
      p.fiber (rhoW.preimageFamily (Y i)) = p.fiber (restrictFamily (MPart i) W) := by
    ext u
    rw [p.fiber_restrictFamily_eq hW]
    change u ∈ genericFiber S p.toFilter (rhoW.preimageFamily (Y i)) ↔ u ∈ p.extend (G i)
    rw [rhoW.mem_genericFiber_preimageFamily_iff]
    constructor
    · rintro ⟨hu, hout⟩
      let x : p.fiber (restrictFamily M W) := ⟨u, hu⟩
      have he := hH.genericMap_eq hW rhoW hRhoW x
      exact (hComp i (cM x)).mp (he ▸ hout)
    · intro hu
      have hSub : p.extend (G i) ⊆ p.fiber M :=
        genericFiber_mono (fun _ hz => ⟨hz.1, hGF i hz.2⟩)
      have hx : u ∈ p.fiber (restrictFamily M W) :=
        (p.fiber_restrictFamily_eq hW M).symm ▸ hSub hu
      let x : p.fiber (restrictFamily M W) := ⟨u, hx⟩
      have he := hH.genericMap_eq hW rhoW hRhoW x
      exact ⟨hx, he.symm ▸ (hComp i (cM x)).mpr hu⟩
  have hNear (i : ι) : ∀ᶠ t in p.toFilter, ∀ u,
      (t, u) ∈ rhoW.preimageFamily (Y i) ↔ (t, u) ∈ restrictFamily (MPart i) W :=
    (genericFiber_eq_iff_eventually (rhoW.definable_preimageFamily (hY i))
      (definable_restrictFamily (hParts i) hWDef)).mp (hFiberPart i)
  obtain ⟨E, hE, hEAll⟩ := p.mem_toFilter_iff.mp (hDiagram.and (eventually_all.mpr hNear))
  let C := W ∩ E
  have hC : p.large C := p.large_inter hW hE
  have hCDef := p.large_definable hC
  let rhoA := rho.toDefinableHomeomorph rhoInv eA hAForward hAInverse
  let lamB := lam.toDefinableHomeomorph lamInv eB hBForward hBInverse
  let rhoC : DefinableHomeomorph S (C ×ˢ F) (restrictFamily X C) := rhoA.restrict
    (fun _ h => ⟨h.1.1.1, mem_univ _, h.2⟩) (fun _ h => ⟨h.1.1.1, h.2⟩)
    (S.definable_prod hCDef hF) (definable_restrictFamily hX hCDef)
    (fun q hq => by
      have hIn : (q.1, rho.toFun q) ∈ X := (rho.mapsInto q hq).2
      change q.1 ∈ C ∧ (q.1, rho.toFun q) ∈ X ↔ q.1 ∈ C ∧ q.2 ∈ F
      simp only [hIn, hq.2.2, and_true])
  let lamC : DefinableHomeomorph S (restrictFamily U C) (restrictFamily U C) := lamB.restrict
    (fun _ h => ⟨h.1.1.2, h.2⟩) (fun _ h => ⟨h.1.1.2, h.2⟩)
    (definable_restrictFamily hU hCDef) (definable_restrictFamily hU hCDef)
    (fun q _ => by
      change q.1 ∈ C ∧ (q.1, lam.toFun q) ∈ U ↔ q.1 ∈ C ∧ q ∈ U
      simp only [U, FullLineFamily, mem_univ, and_true])
  let T : DefinableFamilyTrivialization S X Y C :=
    ⟨F, hF, G, hG, hGF, rhoC, fun _ _ => rfl, fun i q hq => by
      have h := (hEAll hq.1.2).2 i q.2
      change (q.1 ∈ W ∧ q.1 ∈ univ ∧ q.2 ∈ F) ∧ (q.1, rho.toFun q) ∈ Y i ↔
        q.1 ∈ W ∧ q.1 ∈ univ ∧ q.2 ∈ G i at h
      simpa only [hq.1.1, hq.2, mem_univ, true_and] using h⟩
  refine ⟨C, hC, ⟨⟨T, g, hg, lamC, fun _ _ => rfl, ?_⟩⟩⟩
  intro q hq
  have hqW : q ∈ restrictFamily M W := ⟨hq.1.1, mem_univ _, hq.2⟩
  exact (hEAll hq.1.2).1 q.2 hqW

end DefinableType

/-- The compactness and descent parts of Coste 5.24. It suffices to
build a compatible constant model of the function on each generic fiber. -/
theorem OMinStructure.exists_functionTrivialization_partition_of_generic_models (S : OMinStructure)
    [DefinableRealField S] {m n : ℕ} {ι : Type*} [Finite ι] {X : Set (Rn m × Rn n)}
    {f : DefinableFamilyMap S X (FullLineFamily m)} {Y : ι → Set (Rn m × Rn n)}
    (hY : ∀ i, DefinableSetOf S.Definable (Y i))
    (hModels : ∀ p : DefinableType S m, p.HasGenericFunctionModel f Y) :
    ∃ P : Set (Set (Rn m)), IsDefinablePartition S univ P ∧
      ∀ C ∈ P, Nonempty (DefinableFunctionTrivialization S f Y C) :=
  S.exists_functionTrivialization_partition_of_type_local
    (fun p => p.exists_functionTrivialization_of_generic_model hY (hModels p))

end LeanOMIN
