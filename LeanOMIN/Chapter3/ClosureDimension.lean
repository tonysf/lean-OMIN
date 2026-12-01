import LeanOMIN.Chapter3.CoordinatewiseClosure
import LeanOMIN.Chapter3.FiberDimensionComparison
import LeanOMIN.Chapter3.FrontierDimension

open Set

namespace LeanOMIN.OMinStructure

private theorem dim_closure_diff_lt_of_dim_zero (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) (hDim : S.dim A = (0 : WithBot ℕ)) :
    S.dim (closure A \ A) < S.dim A := by
  have hClosed := ((dim_eq_zero_iff hA).mp hDim).2.isClosed
  rw [hClosed.closure_eq, diff_self, dim_empty, hDim]
  exact WithBot.bot_lt_coe _

private theorem dim_coordinateClosure_diff_lt (S : OMinStructure) {n : ℕ}
    (ih : ∀ {A : Set (Rn n)}, S.Definable A → A.Nonempty → S.dim (closure A \ A) < S.dim A)
    {A : Set (Rn (n + 1))} (hA : S.Definable A) (hne : A.Nonempty) (i : Fin (n + 1)) :
    S.dim (coordinateClosure i A \ A) < S.dim A := by
  let e := coordinateFirstEquiv i
  let B := reindexSet e.symm A
  let T := fiberwiseClosure B \ B
  have hB : S.Definable B := S.definable_reindex e.symm hA
  have hT : S.Definable T := S.definable_inter (S.definableFiberwiseClosure hB) (S.definable_compl hB)
  have hBne : B.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨reindexRn e.symm a, mem_reindexSet.mpr (by simpa using ha)⟩
  have hStrict (a : Rn 1) (ha : (coordinateFiber a T).Nonempty) :
      S.dim (coordinateFiber a T) < S.dim (coordinateFiber a B) := by
    have hFiber : coordinateFiber a T = closure (coordinateFiber a B) \ coordinateFiber a B := by
      exact coordinateFiber_fiberwiseClosure_diff B a
    have hneB : (coordinateFiber a B).Nonempty := by
      by_contra hb
      have he := not_nonempty_iff_eq_empty.mp hb
      rw [hFiber, he, closure_empty, diff_empty] at ha
      exact not_nonempty_empty ha
    rw [hFiber]
    exact ih (S.definableCoordinateFiber hB a) hneB
  have hDim := S.dim_lt_of_coordinateFiber_dim_lt hB hT hBne hStrict
  rw [coordinateClosure_diff, S.dim_reindexSet e hT]
  simpa only [B, S.dim_reindexSet e.symm hA] using hDim

/-- Coste 3.22. The closure remainder of a nonempty definable set has strictly
smaller definable dimension. -/
theorem dim_closure_diff_lt (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hne : A.Nonempty) : S.dim (closure A \ A) < S.dim A := by
  induction n with
  | zero =>
    have hDim : S.dim A = (0 : WithBot ℕ) :=
      le_antisymm dim_le_ambient (coe_le_dim_iff.mpr (injectsRn_zero_iff.mpr hne))
    exact S.dim_closure_diff_lt_of_dim_zero hA hDim
  | succ n ih =>
    obtain ⟨d, hDim, _⟩ := exists_dim_eq hne
    by_cases hz : d = 0
    · exact S.dim_closure_diff_lt_of_dim_zero hA (by simpa only [hz] using hDim)
    classical
    let F (i : Fin (n + 1)) := coordinateClosure i A \ A
    let E := (closure A \ A) ∩ {z | ∀ i : Fin (n + 1), z ∉ coordinateClosure i A}
    let pieces := E :: List.ofFn F
    have hDefF (i : Fin (n + 1)) : S.Definable (F i) :=
      S.definable_inter (S.definableCoordinateClosure i hA) (S.definable_compl hA)
    have hDefE : S.Definable E := S.definable_inter
      (S.definable_inter (S.definableClosure hA) (S.definable_compl hA))
      (S.definable_setOf_forall (fun i => S.definable_compl (S.definableCoordinateClosure i hA)))
    have hFinE : E.Finite := (S.finite_iInter_closure_diff_coordinateClosure hA).subset
      (fun _ hx => mem_iInter.mpr (fun i => ⟨hx.1.1, hx.2 i⟩))
    have hDimE : S.dim E < S.dim A := by
      rcases E.eq_empty_or_nonempty with hE | hE
      · rw [hE, dim_empty, hDim]
        exact WithBot.bot_lt_coe _
      · rw [(dim_eq_zero_iff hDefE).mpr ⟨hE, hFinE⟩, hDim]
        exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hz)
    have hPieces (P : Set (Rn (n + 1))) (hP : P ∈ pieces) : S.Definable P ∧ S.dim P < S.dim A := by
      rcases List.mem_cons.mp hP with rfl | hP
      · exact ⟨hDefE, hDimE⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
        exact ⟨hDefF i, S.dim_coordinateClosure_diff_lt (fun hB hBne => ih hB hBne) hA hne i⟩
    have hCover : closure A \ A ⊆ ⋃₀ {P | P ∈ pieces} := by
      intro z hz
      by_cases h : ∃ i : Fin (n + 1), z ∈ coordinateClosure i A
      · obtain ⟨i, hi⟩ := h
        exact ⟨F i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ⟨hi, hz.2⟩⟩
      · exact ⟨E, List.mem_cons_self, ⟨hz, fun i hi => h ⟨i, hi⟩⟩⟩
    apply lt_of_not_ge
    intro hge
    rw [hDim] at hge
    have hinj := (coe_le_dim_iff.mp hge).mono hCover
    obtain ⟨P, hP, hInjP⟩ := (S.injectsRn_sUnion_list_iff (fun P hP => (hPieces P hP).1)).mp hinj
    exact (not_le_of_gt (hPieces P hP).2) (hDim ▸ coe_le_dim_iff.mpr hInjP)

/-- Taking the closure of a definable set preserves dimension. -/
theorem dim_closure (S : OMinStructure) {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) :
    S.dim (closure A) = S.dim A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [closure_empty]
  have he : closure A = A ∪ (closure A \ A) := by
    ext x
    exact ⟨fun hx => (em (x ∈ A)).imp_right fun h => ⟨hx, h⟩,
      fun hx => hx.elim (fun h => subset_closure h) And.left⟩
  have hR : S.Definable (closure A \ A) :=
    S.definable_inter (S.definableClosure hA) (S.definable_compl hA)
  rw [he, dim_union hA hR, max_eq_left (S.dim_closure_diff_lt hA hne).le]

end LeanOMIN.OMinStructure
