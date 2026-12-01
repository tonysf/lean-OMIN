import LeanOMIN.Chapter2.Chapter2Induction
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Separation.Connected

open Set Function Filter
open scoped Topology

namespace LeanOMIN

/-- A continuous map on a product cannot be injective if one fixed-coordinate
slice has interior and the fixed coordinate is not isolated. -/
theorem not_injective_of_slice_interior {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {g : X × Y → Z} (hg : Continuous g) (a : Y) [NeBot (𝓝[≠] a)]
    (hInterior : (interior (range fun x => g (x, a))).Nonempty) : ¬ Injective g := by
  intro hInj
  obtain ⟨z, hz⟩ := hInterior
  obtain ⟨b, hb⟩ := interior_subset hz
  change g (b, a) = z at hb
  let V := (fun y => g (b, y)) ⁻¹' interior (range fun x => g (x, a))
  have hV : IsOpen V := isOpen_interior.preimage (hg.comp (continuous_const.prodMk continuous_id))
  have ha : a ∈ V := by
    change g (b, a) ∈ interior (range fun x => g (x, a))
    rwa [hb]
  have hEq : V = {a} := by
    apply Subset.antisymm
    · intro y hy
      have hy' : g (b, y) ∈ range fun x => g (x, a) := interior_subset hy
      obtain ⟨x, hx⟩ := hy'
      exact (congrArg Prod.snd (hInj hx)).symm
    · simpa only [singleton_subset_iff] using ha
  exact not_isOpen_singleton a (hEq ▸ hV)

/-- Refine specified definable sets until a vector-valued definable map is
continuous on each cell contained in its domain. -/
theorem OMinStructure.cellDecomposition_refined_definableMap (S : OMinStructure)
    {m n : ℕ} (hCD : S.HasRecursiveCellDecomposition m) (hPC : S.HasRecursivePiecewiseContinuity m)
    (sets : List (Set (Rn m))) (hsets : ∀ B ∈ sets, S.Definable B)
    {A : Set (Rn m)} {f : Rn m → Rn n} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    ∃ D : CdcdOf S.Definable m, D.AdaptedTo (A :: sets) ∧
      (∀ c ∈ D.cells, IsCylindricalCell S c) ∧
      ∀ c ∈ D.cells, c.carrier ⊆ A → ContinuousOn f c.carrier := by
  let maps := List.ofFn (fun i : Fin n => (A, fun x => f x i))
  have hMaps : ∀ p ∈ maps, S.Definable p.1 ∧ S.DefinableMap p.1 p.2 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hA, S.definableMap_coordinate hf i⟩
  have hSets : ∀ B ∈ A :: sets, S.Definable B := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact hsets B hB
  obtain ⟨D, hAdapt, hCells, hCont⟩ :=
    S.cellDecomposition_refined hCD (fun hB hg => hPC hB hg) (A :: sets) maps hSets hMaps
  refine ⟨D, fun B hB => hAdapt B (List.mem_append_left _ hB), hCells, ?_⟩
  intro c hc hsub
  apply continuousOn_pi.mpr
  intro i
  exact hCont (A, fun x => f x i) (List.mem_ofFn.mpr ⟨i, rfl⟩) c hc hsub

private theorem not_injective_continuous_definable_of_lt (S : OMinStructure)
    {m n : ℕ} (hmn : m < n) {g : Rn n → Rn m} (hg : S.DefinableMap univ g) (hc : Continuous g)
    (hInd : ∀ {f : Rn m → Rn m}, S.DefinableMap univ f → Injective f →
      (interior (range f)).Nonempty) : ¬ Injective g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have hk : 0 < k := by omega
  letI : Nontrivial (Rn k) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h ⟨0, hk⟩)⟩⟩
  let e := Fin.appendHomeomorph (X := ℝ) m k
  intro hi
  have hGe : Injective (g ∘ e) := hi.comp e.injective
  let f : Rn m → Rn m := fun x => g (Fin.append x (0 : Rn k))
  have hEq (x : Rn m) : (g ∘ e) (x, 0) = f x := rfl
  have hF : S.DefinableMap univ f := S.definable_comp
    (S.definableMap_graphCell_section (S.definable_const _ (0 : Rn k) S.definable_univ)) hg
    (mapsTo_univ _ _)
  have hInjF : Injective f := by
    intro x y heq
    exact congrArg Prod.fst (hGe ((hEq x).trans (heq.trans (hEq y).symm)))
  exact not_injective_of_slice_interior (hc.comp e.continuous) (0 : Rn k) (hInd hF hInjF) hGe

/-- Coste's Lemma 3.15. A definable injection between sets in the same ambient
dimension sends a domain with nonempty interior to an image with nonempty interior. -/
theorem OMinStructure.interior_image_nonempty_of_definable_injOn (S : OMinStructure)
    [DefinableRealField S] {n : ℕ} {A : Set (Rn n)} {f : Rn n → Rn n}
    (hA : S.Definable A) (hInterior : (interior A).Nonempty) (hf : S.DefinableMap A f)
    (hi : InjOn f A) : (interior (f '' A)).Nonempty := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hEmpty
    have hCD := (S.hasSharedPrefixCellDecomposition n).toRecursive
    have hPC := S.hasRecursivePiecewiseContinuity n
    obtain ⟨E, hEAdapt, hECells⟩ := hCD [f '' A] (by simpa using S.definable_image hf)
    let preimage (C : CellOf S.Definable n) := {x ∈ A | f x ∈ C.carrier}
    have hPreimages : ∀ B ∈ E.cells.map preimage, S.Definable B := by
      intro B hB
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hB
      exact S.definable_preimageOn hf C.definable
    obtain ⟨D, hAdapt, hCells, hCont⟩ :=
      S.cellDecomposition_refined_definableMap hCD hPC (E.cells.map preimage) hPreimages hA hf
    obtain ⟨x, hx, B, hB, hDimB, hxB⟩ := dense_iff_inter_open.mp
      (D.dense_fullDimension hCells) (interior A) isOpen_interior hInterior
    have hxA := interior_subset hx
    have hBA : B.carrier ⊆ A := (hAdapt A List.mem_cons_self B hB).resolve_right
      (fun hdis => disjoint_left.mp hdis hxB hxA)
    obtain ⟨C, hC, hfxC⟩ := E.cover (f x)
    have hCImage : C.carrier ⊆ f '' A := (hEAdapt (f '' A) (by simp) C hC).resolve_right
      (fun hdis => disjoint_left.mp hdis hfxC ⟨x, hxA, rfl⟩)
    have hDimC : C.shape.dim < n := by
      rcases (hECells C hC).dimension_dichotomy with ⟨_, hOpen⟩ | ⟨hDim, _⟩
      · exact (hEmpty (C.isConnected.1.mono (interior_maximal hCImage hOpen))).elim
      · exact hDim
    have hBC : MapsTo f B.carrier C.carrier := by
      have hMem : preimage C ∈ A :: E.cells.map preimage :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hC)
      have hSub : B.carrier ⊆ preimage C := (hAdapt (preimage C) hMem B hB).resolve_right
        (fun hdis => disjoint_left.mp hdis hxB ⟨hxA, hfxC⟩)
      exact fun _ hy => (hSub hy).2
    have hChartB := (hCells B hB).exists_definableContinuousBijectionWithInverse
    rw [hDimB] at hChartB
    obtain ⟨φ, _, hφ, hφCont, _, _, hφBij, _⟩ := hChartB
    obtain ⟨φC, ψ, _, _, hψ, hψCont, _, hInv⟩ :=
      (hECells C hC).exists_definableContinuousBijectionWithInverse
    let g : Rn n → Rn C.shape.dim := ψ ∘ (f ∘ φ)
    have hMap : MapsTo (f ∘ φ) univ C.carrier := hBC.comp hφBij.mapsTo
    have hg : S.DefinableMap univ g := S.definable_comp
      (S.definable_comp hφ (S.definable_restrict hBA B.definable hf) hφBij.mapsTo) hψ hMap
    have hgCont : Continuous g := continuousOn_univ.mp
      (hψCont.comp ((hCont B hB hBA).comp hφCont.continuousOn hφBij.mapsTo) hMap)
    have hψInj : InjOn ψ C.carrier := hInv.2.injOn
    have hgInj : Injective g := by
      intro y z hyz
      exact hφBij.injOn (mem_univ y) (mem_univ z)
        (hi (hBA (hφBij.mapsTo (mem_univ y))) (hBA (hφBij.mapsTo (mem_univ z)))
          (hψInj (hMap (mem_univ y)) (hMap (mem_univ z)) hyz))
    refine not_injective_continuous_definable_of_lt S hDimC hg hgCont ?_ hgInj
    intro q hq hqInj
    simpa only [image_univ] using ih C.shape.dim hDimC S.definable_univ
      (by simp : (interior (univ : Set (Rn C.shape.dim))).Nonempty) hq hqInj.injOn

/-- A definable injection on all of `Rn n` cannot lower the ambient dimension. -/
theorem OMinStructure.le_of_definable_injOn_univ (S : OMinStructure) [DefinableRealField S]
    {n m : ℕ} {f : Rn n → Rn m} (hf : S.DefinableMap univ f) (hi : InjOn f univ) : n ≤ m := by
  by_contra! hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hk : 0 < k := by omega
  letI : Nontrivial (Rn k) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h ⟨0, hk⟩)⟩⟩
  let e := Fin.appendHomeomorph (X := ℝ) m k
  let g : Rn (m + k) → Rn (m + k) := fun x => Fin.append (f x) (0 : Rn k)
  have hSection : S.DefinableMap (univ : Set (Rn m)) (fun y => Fin.append y (0 : Rn k)) :=
    S.definableMap_graphCell_section (S.definable_const _ (0 : Rn k) S.definable_univ)
  have hg : S.DefinableMap univ g := S.definable_comp hf hSection (mapsTo_univ _ _)
  have hgInj : InjOn g univ := by
    intro x hx y hy hxy
    have he : e (f x, 0) = e (f y, 0) := hxy
    exact hi hx hy (congrArg Prod.fst (e.injective he))
  let P := (univ : Set (Rn m)) ×ˢ ({0} : Set (Rn k))
  have hSub : g '' univ ⊆ e '' P := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨(f x, 0), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
  have hEmpty : interior (e '' P) = ∅ := by
    rw [← e.image_interior]
    dsimp only [P]
    rw [interior_prod_eq, interior_singleton]
    simp
  have hInterior := S.interior_image_nonempty_of_definable_injOn S.definable_univ (by simp) hg hgInj
  have hImpossible := hInterior.mono (interior_mono hSub)
  rw [hEmpty] at hImpossible
  exact hImpossible.ne_empty rfl

end LeanOMIN
