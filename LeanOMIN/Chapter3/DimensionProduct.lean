import LeanOMIN.Chapter3.DimensionValue

open Set

namespace LeanOMIN.OMinStructure

variable {S : OMinStructure} {m n : ℕ}

private theorem dim_rawProdSet_cells [DefinableRealField S]
    {C : CellOf S.Definable m} {D : CellOf S.Definable n}
    (hC : IsCylindricalCell S C) (hD : IsCylindricalCell S D) :
    S.dim (rawProdSet m n C.carrier D.carrier) =
      (C.shape.dim : WithBot ℕ) + (D.shape.dim : WithBot ℕ) := by
  obtain ⟨φ, hφ, hφbij⟩ := hC.exists_definableBijection
  obtain ⟨ψ, hψ, hψbij⟩ := hD.exists_definableBijection
  let e := splitAtEquiv C.shape.dim D.shape.dim
  let F : Rn (C.shape.dim + D.shape.dim) → Rn (m + n) :=
    fun z => Fin.append (φ (e z).1) (ψ (e z).2)
  have hLeft : S.DefinableMap univ (fun z => (e z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb D.shape.dim) S.definable_univ
  have hRight : S.DefinableMap univ (fun z => (e z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb C.shape.dim) S.definable_univ
  have hF : S.DefinableMap univ F :=
    definableMap_append (S.definable_comp hLeft hφ (mapsTo_univ _ _))
      (S.definable_comp hRight hψ (mapsTo_univ _ _))
  have hBij : BijOn F univ (rawProdSet m n C.carrier D.carrier) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z _
      exact mem_rawProdSet.mpr (by
        simp only [F, splitAtEquiv_fin_append]
        exact ⟨hφbij.mapsTo (mem_univ _), hψbij.mapsTo (mem_univ _)⟩)
    · intro z _ w _ h
      apply e.injective
      have h := congrArg (splitAtEquiv m n) h
      simp only [F, splitAtEquiv_fin_append] at h
      exact Prod.ext (hφbij.injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst h))
        (hψbij.injOn (mem_univ _) (mem_univ _) (congrArg Prod.snd h))
    · intro z hz
      have hz := mem_rawProdSet.mp hz
      obtain ⟨x, _, hx⟩ := hφbij.surjOn hz.1
      obtain ⟨y, _, hy⟩ := hψbij.surjOn hz.2
      refine ⟨Fin.append x y, mem_univ _, ?_⟩
      change Fin.append (φ (e (Fin.append x y)).1) (ψ (e (Fin.append x y)).2) = z
      have hxy : e (Fin.append x y) = (x, y) := splitAtEquiv_fin_append x y
      rw [hxy, hx, hy, ← splitAtEquiv_symm_apply]
      exact (splitAtEquiv m n).symm_apply_apply z
  rw [← hBij.image_eq, dim_image_eq hF hBij.injOn, dim_univ]
  rfl

private theorem exists_adaptedCover {k : ℕ} {A : Set (Rn k)} (D : CdcdOf S.Definable k)
    (hAdapt : D.AdaptedTo [A]) :
    ∃ L : List (CellOf S.Definable k), (∀ c ∈ L, c ∈ D.cells ∧ c.carrier ⊆ A) ∧
      ∀ x ∈ A, ∃ c ∈ L, x ∈ c.carrier := by
  classical
  refine ⟨D.cells.filter (fun c => decide (c.carrier ⊆ A)), ?_, ?_⟩
  · intro c hc
    obtain ⟨hc, hSub⟩ := List.mem_filter.mp hc
    exact ⟨hc, of_decide_eq_true hSub⟩
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := D.cover x
    have hSub : c.carrier ⊆ A := (hAdapt A (by simp) c hc).resolve_right
      (fun hdis => disjoint_left.mp hdis hxc hx)
    exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hSub⟩, hxc⟩

/-- Coste 3.17(5): dimension is additive under Cartesian products. -/
theorem dim_rawProdSet [DefinableRealField S] {A : Set (Rn m)} {B : Set (Rn n)}
    (hA : S.Definable A) (hB : S.Definable B) :
    S.dim (rawProdSet m n A B) = S.dim A + S.dim B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hEmpty : rawProdSet m n ∅ B = ∅ := by ext z; simp
    simp [hEmpty]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · have hEmpty : rawProdSet m n A ∅ = ∅ := by ext z; simp
    simp [hEmpty]
  obtain ⟨P, hPAdapt, hPCells⟩ := (S.chapter2 m).2.2.1 [A] (by simpa using hA)
  obtain ⟨Q, hQAdapt, hQCells⟩ := (S.chapter2 n).2.2.1 [B] (by simpa using hB)
  apply le_antisymm
  · obtain ⟨L, hLA, hCoverA⟩ := exists_adaptedCover P hPAdapt
    obtain ⟨M, hMB, hCoverB⟩ := exists_adaptedCover Q hQAdapt
    let products := L.flatMap (fun c => M.map (fun d => rawProdSet m n c.carrier d.carrier))
    have hDef (T : Set (Rn (m + n))) (hT : T ∈ products) : S.Definable T := by
      obtain ⟨c, _, hT⟩ := List.mem_flatMap.mp hT
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hT
      exact S.definable_prod c.definable d.definable
    have hCover : rawProdSet m n A B ⊆ ⋃₀ {T | T ∈ products} := by
      intro z hz
      have hz := mem_rawProdSet.mp hz
      obtain ⟨c, hc, hzc⟩ := hCoverA _ hz.1
      obtain ⟨d, hd, hzd⟩ := hCoverB _ hz.2
      exact mem_sUnion.mpr ⟨_, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩,
        mem_rawProdSet.mpr ⟨hzc, hzd⟩⟩
    apply (dim_mono hCover).trans
    apply (dim_sUnion_list_le_iff hDef).mpr
    intro T hT
    obtain ⟨c, hc, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
    have hC := hPCells c (hLA c hc).1
    have hD := hQCells d (hMB d hd).1
    rw [dim_rawProdSet_cells hC hD, ← hC.dim_eq, ← hD.dim_eq]
    exact add_le_add (dim_mono (hLA c hc).2) (dim_mono (hMB d hd).2)
  · obtain ⟨c, hc, hcA, hDimA⟩ := exists_dim_eq_cell P hPAdapt hPCells hAne
    obtain ⟨d, hd, hdB, hDimB⟩ := exists_dim_eq_cell Q hQAdapt hQCells hBne
    rw [hDimA, hDimB, ← dim_rawProdSet_cells (hPCells c hc) (hQCells d hd)]
    apply dim_mono
    intro z hz
    have hz := mem_rawProdSet.mp hz
    exact mem_rawProdSet.mpr ⟨hcA hz.1, hdB hz.2⟩

end LeanOMIN.OMinStructure
