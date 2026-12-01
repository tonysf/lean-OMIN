import LeanOMIN.Chapter3.FiberClosure
import Mathlib.Data.Fintype.Pi

open Set

namespace LeanOMIN

/-- Coordinate reindexing is a homeomorphism of Euclidean spaces. -/
def reindexHomeomorph {m n : ℕ} (e : Fin m ≃ Fin n) : Rn m ≃ₜ Rn n where
  toEquiv := reindexRn e
  continuous_toFun := continuous_pi fun j => continuous_apply (e.symm j)
  continuous_invFun := continuous_pi fun i => continuous_apply (e i)

theorem closure_reindexSet {m n : ℕ} (e : Fin m ≃ Fin n) (A : Set (Rn m)) :
    closure (reindexSet e A) = reindexSet e (closure A) :=
  ((reindexHomeomorph e).symm.preimage_closure A).symm

@[simp] theorem reindexSet_symm_reindexSet {m n : ℕ} (e : Fin m ≃ Fin n) (A : Set (Rn m)) :
    reindexSet e.symm (reindexSet e A) = A := by
  ext x
  have he : (reindexRn e.symm).symm x = reindexRn e x := rfl
  change (reindexRn e).symm ((reindexRn e.symm).symm x) ∈ A ↔ x ∈ A
  rw [he, Equiv.symm_apply_apply]

/-- Arrange the coordinates with the specified coordinate first. -/
def coordinateFirstEquiv {n : ℕ} (i : Fin (n + 1)) : Fin (1 + n) ≃ Fin (n + 1) :=
  (finCongr (Nat.add_comm 1 n)).trans (Equiv.swap 0 i)

@[simp] theorem coordinateFirstEquiv_apply_first {n : ℕ} (i : Fin (n + 1)) :
    coordinateFirstEquiv i (Fin.castAdd n (0 : Fin 1)) = i := by
  have hZero : finCongr (Nat.add_comm 1 n) (Fin.castAdd n (0 : Fin 1)) = 0 := by
    apply Fin.ext
    rfl
  simp only [coordinateFirstEquiv, Equiv.trans_apply, hZero, Equiv.swap_apply_left]

@[simp] theorem firstCoordinate_reindex {n : ℕ} (i : Fin (n + 1)) (z : Rn (n + 1)) :
    rn1ToScalar (splitAtEquiv 1 n ((reindexRn (coordinateFirstEquiv i)).symm z)).1 = z i := by
  let w := (reindexRn (coordinateFirstEquiv i)).symm z
  have hFirst : rn1ToScalar (splitAtEquiv 1 n w).1 = w (Fin.castAdd n (0 : Fin 1)) := by
    obtain ⟨⟨a, y⟩, hw⟩ := (splitAtEquiv 1 n).symm.surjective w
    rw [← hw, splitAtEquiv_symm_apply, splitAtEquiv_fin_append, Fin.append_left]
    rfl
  simpa only [w, reindexRn_symm_apply, coordinateFirstEquiv_apply_first] using hFirst

/-- Close every slice of `A` at a fixed value of coordinate `i`. -/
def coordinateClosure {n : ℕ} (i : Fin (n + 1)) (A : Set (Rn (n + 1))) : Set (Rn (n + 1)) :=
  reindexSet (coordinateFirstEquiv i) (fiberwiseClosure (reindexSet (coordinateFirstEquiv i).symm A))

theorem coordinateClosure_diff {n : ℕ} (i : Fin (n + 1)) (A : Set (Rn (n + 1))) :
    coordinateClosure i A \ A =
      reindexSet (coordinateFirstEquiv i)
        (fiberwiseClosure (reindexSet (coordinateFirstEquiv i).symm A) \
          reindexSet (coordinateFirstEquiv i).symm A) := by
  let e := coordinateFirstEquiv i
  let B := reindexSet e.symm A
  have hB : reindexSet e B = A := reindexSet_symm_reindexSet e.symm A
  change reindexSet e (fiberwiseClosure B) \ A = reindexSet e (fiberwiseClosure B \ B)
  rw [← hB]
  rfl

@[simp] theorem coordinateFiber_fiberwiseClosure_diff {m n : ℕ}
    (A : Set (Rn (m + n))) (x : Rn m) :
    coordinateFiber x (fiberwiseClosure A \ A) = closure (coordinateFiber x A) \ coordinateFiber x A := by
  ext y
  exact and_congr_left fun _ => fin_append_mem_fiberwiseClosure

theorem coordinateClosure_subset_closure {n : ℕ} (i : Fin (n + 1)) (A : Set (Rn (n + 1))) :
    coordinateClosure i A ⊆ closure A := by
  let e := coordinateFirstEquiv i
  calc
    coordinateClosure i A ⊆ reindexSet e (closure (reindexSet e.symm A)) :=
      preimage_mono (fiberwiseClosure_subset_closure _)
    _ = closure A := by
      rw [← closure_reindexSet]
      exact congrArg closure (reindexSet_symm_reindexSet e.symm A)

theorem subset_coordinateClosure {n : ℕ} (i : Fin (n + 1)) (A : Set (Rn (n + 1))) :
    A ⊆ coordinateClosure i A := by
  intro z hz
  let e := coordinateFirstEquiv i
  let w := (reindexRn e).symm z
  have hw : w ∈ reindexSet e.symm A := by
    change reindexRn e ((reindexRn e).symm z) ∈ A
    simpa only [Equiv.apply_symm_apply] using hz
  change (splitAtEquiv 1 n w).2 ∈ closure (coordinateFiber (splitAtEquiv 1 n w).1 (reindexSet e.symm A))
  apply subset_closure
  change Fin.append (splitAtEquiv 1 n w).1 (splitAtEquiv 1 n w).2 ∈ reindexSet e.symm A
  rwa [← splitAtEquiv_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

namespace OMinStructure

theorem dim_reindexSet (S : OMinStructure) {m n : ℕ}
    (e : Fin m ≃ Fin n) {A : Set (Rn m)} (hA : S.Definable A) :
    S.dim (reindexSet e A) = S.dim A := by
  rw [reindexSet, ← Equiv.image_eq_preimage_symm]
  exact S.dim_image_eq (S.definableMap_coordinateEmbedding e.symm.toEmbedding hA)
    (reindexRn e).injective.injOn

theorem definableCoordinateClosure (S : OMinStructure) {n : ℕ}
    (i : Fin (n + 1)) {A : Set (Rn (n + 1))} (hA : S.Definable A) :
    S.Definable (coordinateClosure i A) :=
  S.definable_reindex _ (S.definableFiberwiseClosure (S.definable_reindex _ hA))

/-- The discrepancy between ambient and slice-wise closure projects to finitely many
values in the sliced coordinate. -/
theorem finite_coordinate_image_closure_diff_coordinateClosure (S : OMinStructure)
    {n : ℕ} (i : Fin (n + 1)) {A : Set (Rn (n + 1))} (hA : S.Definable A) :
    ((fun z => z i) '' (closure A \ coordinateClosure i A)).Finite := by
  let e := coordinateFirstEquiv i
  let B := reindexSet e.symm A
  let D := fiberClosureDiscrepancy (m := 1) (n := n) B
  have hB : S.Definable B := S.definable_reindex _ hA
  have hD : D.Finite := by
    by_contra hInf
    exact (not_le_of_gt (S.dim_fiberClosureDiscrepancy_lt hB))
      (S.coe_le_dim_iff.mpr ((S.injectsRn_one_iff_infinite (S.definableFiberClosureDiscrepancy hB)).mpr hInf))
  apply (hD.image rn1ToScalar).subset
  rintro _ ⟨z, ⟨hz, hzNot⟩, rfl⟩
  let w := (reindexRn e).symm z
  have hw : w ∈ closure B := by
    change w ∈ closure (reindexSet e.symm A)
    rw [closure_reindexSet]
    change reindexRn e ((reindexRn e).symm z) ∈ closure A
    simpa only [Equiv.apply_symm_apply] using hz
  have hwNot : w ∉ fiberwiseClosure B := hzNot
  obtain ⟨⟨a, y⟩, hwy⟩ := (splitAtEquiv 1 n).symm.surjective w
  rw [splitAtEquiv_symm_apply] at hwy
  refine ⟨a, ?_, ?_⟩
  · change a ∈ fiberClosureDiscrepancy B
    rw [fiberClosureDiscrepancy_eq_projection]
    refine ⟨y, ?_⟩
    rw [hwy]
    exact ⟨hw, hwNot⟩
  · have hFirst := firstCoordinate_reindex i z
    change rn1ToScalar (splitAtEquiv 1 n w).1 = z i at hFirst
    rwa [← hwy, splitAtEquiv_fin_append] at hFirst

/-- Only finitely many points of the closure fail to lie in the slice-wise
closure for every coordinate. -/
theorem finite_iInter_closure_diff_coordinateClosure (S : OMinStructure) {n : ℕ}
    {A : Set (Rn (n + 1))} (hA : S.Definable A) :
    (⋂ i : Fin (n + 1), closure A \ coordinateClosure i A).Finite := by
  let values (i : Fin (n + 1)) := (fun z => z i) '' (closure A \ coordinateClosure i A)
  have hFinite : ∀ i, (values i).Finite :=
    fun i => S.finite_coordinate_image_closure_diff_coordinateClosure i hA
  exact (Set.Finite.pi' hFinite).subset fun z hz i => ⟨z, mem_iInter.mp hz i, rfl⟩

end OMinStructure

end LeanOMIN
