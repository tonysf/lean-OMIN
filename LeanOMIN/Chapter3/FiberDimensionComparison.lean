import LeanOMIN.Chapter3.FiberDimensionFormula

open Set

namespace LeanOMIN

/-- Coste, Exercise 3.19. Strictly smaller fibers wherever the second family
has a point imply strictly smaller total dimension. -/
theorem OMinStructure.dim_lt_of_coordinateFiber_dim_lt (S : OMinStructure) {m n : ℕ}
    {A B : Set (Rn (m + n))} (hA : S.Definable A) (hB : S.Definable B)
    (hAne : A.Nonempty)
    (hStrict : ∀ a : Rn m, (coordinateFiber a B).Nonempty →
      S.dim (coordinateFiber a B) < S.dim (coordinateFiber a A)) :
    S.dim B < S.dim A := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rw [S.dim_empty]
    exact bot_lt_iff_ne_bot.mpr (fun h => hAne.ne_empty (OMinStructure.dim_eq_bot_iff.mp h))
  obtain ⟨P, _, hP⟩ := S.exists_cellDecomposition_constantFiberDimension hA
  obtain ⟨Q, _, hQ⟩ := S.exists_cellDecomposition_constantFiberDimension hB
  let base (c d : CellOf S.Definable m) := c.carrier ∩ d.carrier
  let piece (c d : CellOf S.Definable m) := B ∩ rawProdSet m n (base c d) univ
  let pieces := P.cells.flatMap (fun c => Q.cells.map (piece c))
  have hBase (c d : CellOf S.Definable m) : S.Definable (base c d) :=
    S.definable_inter c.definable d.definable
  have hPieces (T : Set (Rn (m + n))) (hT : T ∈ pieces) : S.Definable T := by
    obtain ⟨c, _, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hT
    exact S.definable_inter hB (S.definable_prod (hBase c d) S.definable_univ)
  have hCover : B ⊆ ⋃₀ {T | T ∈ pieces} := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := P.cover (splitAtEquiv m n z).1
    obtain ⟨d, hd, hzd⟩ := Q.cover (splitAtEquiv m n z).1
    exact mem_sUnion.mpr ⟨piece c d, List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hd⟩,
      ⟨hz, mem_rawProdSet.mpr ⟨⟨hzc, hzd⟩, mem_univ _⟩⟩⟩
  obtain ⟨k, hk, hInj⟩ := OMinStructure.exists_dim_eq (S := S) hBne
  obtain ⟨T, hT, hInjT⟩ := (OMinStructure.injectsRn_sUnion_list_iff hPieces).mp (hInj.mono hCover)
  obtain ⟨c, hc, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
  obtain ⟨z, hz⟩ := OMinStructure.injectsRn_zero_iff.mp (hInjT.of_le (Nat.zero_le k))
  obtain ⟨⟨a, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
  rw [splitAtEquiv_symm_apply] at hz
  have ha : a ∈ base c d := by
    simpa only [splitAtEquiv_fin_append] using (mem_rawProdSet.mp hz.2).1
  have hy : y ∈ coordinateFiber a B := hz.1
  have hBaseNe : S.dim (base c d) ≠ ⊥ :=
    fun h => (show (base c d).Nonempty from ⟨a, ha⟩).ne_empty (OMinStructure.dim_eq_bot_iff.mp h)
  obtain ⟨u, hU⟩ := hP c hc
  obtain ⟨v, hV⟩ := hQ d hd
  have hlt : v < u := by
    rw [← hU a ha.1, ← hV a ha.2]
    exact hStrict a ⟨y, hy⟩
  calc
    S.dim B ≤ S.dim (piece c d) := by
      rw [hk]
      exact OMinStructure.coe_le_dim_iff.mpr hInjT
    _ = S.dim (base c d) + v :=
      S.dim_inter_rawProdSet_univ_of_const_coordinateFiberDim hB (hBase c d) (fun x hx => hV x hx.2)
    _ < S.dim (base c d) + u := WithBot.add_lt_add_left hBaseNe hlt
    _ = S.dim (A ∩ rawProdSet m n (base c d) univ) :=
      (S.dim_inter_rawProdSet_univ_of_const_coordinateFiberDim hA (hBase c d)
        (fun x hx => hU x hx.1)).symm
    _ ≤ S.dim A := OMinStructure.dim_mono inter_subset_left

end LeanOMIN
