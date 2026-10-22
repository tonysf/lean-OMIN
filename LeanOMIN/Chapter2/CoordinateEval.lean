import LeanOMIN.Chapter2.CrossPatterns

open Set

namespace LeanOMIN

/-! ### Definability of coordinate evaluation -/

@[simp] theorem mem_encodeSet_rn_prod_real {n : ℕ} {A : Set (Rn n × ℝ)}
    {z : Rn (n + 1)} :
    z ∈ encodeSet (Rn n × ℝ) A ↔
      ((splitAtEquiv n 1 z).1, rn1ToScalar (splitAtEquiv n 1 z).2) ∈ A := by
  rfl

namespace OMinStructure

/-- Evaluation at a fixed coordinate is a definable map on all of `Rn n`. -/
theorem definableCoordinateEval (S : OMinStructure) {n : ℕ} (i : Fin n) :
    S.DefinableMap (Set.univ : Set (Rn n)) (fun x => x i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      let hDim : 2 + m = (m + 1) + 1 := by omega
      let e : Fin (2 + m) ≃ Fin ((m + 1) + 1) := finCongr hDim
      let ii : Fin (2 + m) := e.symm (Fin.castAdd 1 i)
      let jj : Fin (2 + m) := e.symm (Fin.last (m + 1))
      have hij : ii ≠ jj := by
        intro h
        have h' := congrArg e h
        have hcast : Fin.castAdd 1 i = Fin.last (m + 1) := by
          simpa [ii, jj] using h'
        have hval := congrArg Fin.val hcast
        simp only [Fin.val_castAdd, Fin.val_last] at hval
        omega
      let EqRaw : Set (Rn (2 + m)) :=
        (liftPairSet ii jj rawLtSet ∪ liftPairSet jj ii rawLtSet)ᶜ
      let EqGraph : Set (Rn ((m + 1) + 1)) := reindexSet e EqRaw
      have hLt : S.Definable rawLtSet := by
        simpa [rawLtSet, DefinableSetOf] using S.definableLt
      have hEqRaw : S.Definable EqRaw := by
        dsimp [EqRaw]
        exact S.definable_compl <| S.definable_union
          (definable_liftPairSet (i := ii) (j := jj) hLt)
          (definable_liftPairSet (i := jj) (j := ii) hLt)
      have hEqGraph : S.Definable EqGraph := by
        dsimp [EqGraph]
        exact S.definableReindex e hEqRaw
      have hEq : EqGraph =
          encodeSet (Rn (m + 1) × ℝ)
            (rawGraph (Set.univ : Set (Rn (m + 1))) (fun x => x i)) := by
        ext z
        dsimp [EqGraph]
        rw [mem_reindexSet]
        dsimp [EqRaw]
        rw [mem_compl_iff, mem_union]
        rw [mem_liftPairSet_iff hij, mem_liftPairSet_iff (Ne.symm hij)]
        rw [fin_append_mem_rawLtSet, fin_append_mem_rawLtSet]
        rw [mem_encodeSet_rn_prod_real]
        simp only [rawGraph, Set.mem_setOf_eq, Set.mem_univ, true_and]
        have hei : e ii = Fin.castAdd 1 i := by simp [ii]
        have hej : e jj = Fin.last (m + 1) := by simp [jj]
        simp only [reindexRn_symm_apply, hei, hej]
        have hfirst : (splitAtEquiv (m + 1) 1 z).1 i = z (Fin.castAdd 1 i) := by
          simp [splitAtEquiv]
        have hlast : rn1ToScalar (splitAtEquiv (m + 1) 1 z).2 = z (Fin.last (m + 1)) := by
          change z (Fin.natAdd (m + 1) (0 : Fin 1)) = z (Fin.last (m + 1))
          congr 1
        rw [hfirst, hlast]
        simp only [rn1ToScalar_scalarToRn1]
        constructor
        · intro h
          have h₁ : ¬ z (Fin.castAdd 1 i) < z (Fin.last (m + 1)) :=
            fun hlt => h (Or.inl hlt)
          have h₂ : ¬ z (Fin.last (m + 1)) < z (Fin.castAdd 1 i) :=
            fun hlt => h (Or.inr hlt)
          exact le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
        · intro heq hlt
          rcases hlt with hlt | hlt <;> rw [heq] at hlt <;> exact (lt_irrefl _ hlt)
      simpa [DefinableMapOf, DefinableSetOf, hEq] using hEqGraph

/-- Every coordinate of a definable map into `Rn n` is a definable scalar map. -/
theorem definableMap_coordinate (S : OMinStructure)
    {α : Type} [RnEncoding α] {n : ℕ} {A : Set α} {f : α → Rn n}
    (hf : S.DefinableMap A f) (i : Fin n) :
    S.DefinableMap A (fun x => f x i) := by
  have hmap : MapsTo f A (Set.univ : Set (Rn n)) := by
    intro x hx
    exact Set.mem_univ _
  have hcomp : DefinableMapOf S.Definable A ((fun y : Rn n => y i) ∘ f) :=
    S.definable_comp
      (show DefinableMapOf S.Definable A f from hf)
      (show DefinableMapOf S.Definable (Set.univ : Set (Rn n))
          (fun y : Rn n => y i) from S.definableCoordinateEval i)
      hmap
  simpa [Function.comp_def] using hcomp

end OMinStructure

end LeanOMIN
