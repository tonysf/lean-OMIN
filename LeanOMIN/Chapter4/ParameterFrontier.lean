import LeanOMIN.Chapter4.FrontierStacks
import LeanOMIN.Chapter3.FiberClosure
import LeanOMIN.Chapter4.VerticalCoordinates

open Set Function

namespace LeanOMIN

/-- The family consisting of the frontiers of the coordinate fibers. -/
def fiberwiseFrontier {m n : ℕ} (A : Set (Rn (m + n))) : Set (Rn (m + n)) :=
  fiberwiseClosure (m := m) (n := n) A ∩ fiberwiseClosure (m := m) (n := n) Aᶜ

@[simp] theorem coordinateFiber_fiberwiseFrontier {m n : ℕ} (A : Set (Rn (m + n))) (x : Rn m) :
    coordinateFiber x (fiberwiseFrontier (m := m) (n := n) A) = frontier (coordinateFiber x A) := by
  ext y
  rw [frontier_eq_closure_inter_closure]
  change (Fin.append x y ∈ fiberwiseClosure A ∧ Fin.append x y ∈ fiberwiseClosure Aᶜ) ↔ _
  rw [fin_append_mem_fiberwiseClosure, fin_append_mem_fiberwiseClosure, mem_inter_iff]
  rfl

theorem fiberwiseFrontier_subset_frontier {m n : ℕ} (A : Set (Rn (m + n))) :
    fiberwiseFrontier (m := m) (n := n) A ⊆ frontier A := by
  rw [frontier_eq_closure_inter_closure]
  exact inter_subset_inter (fiberwiseClosure_subset_closure A) (fiberwiseClosure_subset_closure Aᶜ)

theorem OMinStructure.definableFiberwiseFrontier (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    S.Definable (fiberwiseFrontier (m := m) (n := n) A) :=
  S.definable_inter (S.definableFiberwiseClosure hA) (S.definableFiberwiseClosure (S.definable_compl hA))

/-- Taking a fixed coordinate fiber preserves compactness. -/
theorem isCompact_coordinateFiber {m n : ℕ} {A : Set (Rn (m + n))} (hA : IsCompact A) (x : Rn m) :
    IsCompact (coordinateFiber x A) := by
  let e := Fin.appendHomeomorph (X := ℝ) m n
  let g (y : Rn n) := e (x, y)
  let p (z : Rn (m + n)) := (e.symm z).2
  have hp : Continuous p := e.symm.continuous.snd
  have hg : Continuous g := e.continuous.comp (continuous_const.prodMk continuous_id)
  have hClosed : IsClosed (coordinateFiber x A) := hA.isClosed.preimage hg
  refine (hA.image hp).of_isClosed_subset hClosed ?_
  intro y hy
  exact ⟨g y, hy, congrArg Prod.snd (e.symm_apply_apply (x, y))⟩

/-- The last-coordinate frontier of a family is contained in the
frontier taken separately in each parameter fiber. -/
theorem fiberFrontier_subset_fiberwiseFrontier {m n : ℕ} (A : Set (Rn (m + (n + 1)))) :
    fiberFrontier (m := m + n) A ⊆ fiberwiseFrontier (m := m) (n := n + 1) A := by
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv m (n + 1)).symm.surjective z
  rw [splitAtEquiv_symm_apply] at hz ⊢
  obtain ⟨⟨w, t⟩, rfl⟩ := (appendRealLinearEquiv n).surjective y
  rw [appendRealLinearEquiv_apply] at hz ⊢
  have hAssoc (r : ℝ) : Fin.append (Fin.append x w) (scalarToRn1 r) =
      Fin.append x (Fin.append w (scalarToRn1 r)) := by
    simpa using Fin.append_assoc x w (scalarToRn1 r)
  have hReal : realFiber A (Fin.append x w) = realFiber (coordinateFiber x A) w := by
    ext r
    change Fin.append (Fin.append x w) (scalarToRn1 r) ∈ A ↔
      Fin.append x (Fin.append w (scalarToRn1 r)) ∈ A
    rw [hAssoc]
  rw [← hAssoc] at hz
  have hF := fin_append_mem_fiberFrontier.mp hz
  rw [hReal] at hF
  change Fin.append w (scalarToRn1 t) ∈ coordinateFiber x (fiberwiseFrontier A)
  rw [coordinateFiber_fiberwiseFrontier]
  exact fiberFrontier_subset_frontier (coordinateFiber x A) (fin_append_mem_fiberFrontier.mpr hF)

end LeanOMIN
