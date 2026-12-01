import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.MapOperations

open Set

namespace LeanOMIN

/-- The real fiber of a family over a base point. -/
def realFiber {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) : Set ℝ :=
  {s | Fin.append x (scalarToRn1 s) ∈ A}

/-- Membership in the real fibers is the original relation in scalar coordinates. -/
theorem definable_realFiberRelation {S : OMinStructure} {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) : DefinableSetOf S.Definable {p : Rn m × ℝ | p.2 ∈ realFiber A p.1} := by
  change S.Definable (encodeSet (Rn m × ℝ) _)
  convert hA using 1
  ext z
  rw [mem_encodeSet_rn_prod_real]
  change Fin.append (splitAtEquiv m 1 z).1 (scalarToRn1 (rn1ToScalar (splitAtEquiv m 1 z).2)) ∈ A ↔ _
  rw [scalarToRn1_rn1ToScalar, ← splitAtEquiv_symm_apply, Equiv.symm_apply_apply]

theorem OMinStructure.definableRealFiber (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (x : Rn m) : DefinableSetOf S.Definable (realFiber A x) := by
  have hx : S.DefinableMap (Set.univ : Set ℝ) (fun _ => x) :=
    S.definable_const _ x S.definable_univ
  have ht : S.DefinableMap (Set.univ : Set ℝ) (fun t => t) := by
    simpa only [one_mul, add_zero] using S.definableRealAffine 1 0
  have h := S.definable_preimageOn (S.definableMap_prodMk hx ht) (definable_realFiberRelation hA)
  simpa only [Set.mem_univ, true_and] using h

/-- The family consisting of the closures of the individual real fibers. -/
def fiberClosure {m : ℕ} (A : Set (Rn (m + 1))) : Set (Rn (m + 1)) :=
  encodeSet (Rn m × ℝ) {p : Rn m × ℝ | p.2 ∈ closure (realFiber A p.1)}

@[simp] theorem fin_append_mem_fiberClosure {m : ℕ} {A : Set (Rn (m + 1))} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ fiberClosure A ↔ t ∈ closure (realFiber A x) := by
  rw [fiberClosure, mem_encodeSet_rn_prod_real, splitAtEquiv_fin_append, rn1ToScalar_scalarToRn1]
  rfl

/-- A point is outside its fiber closure precisely when some open interval around it misses
the entire fiber. This order-theoretic test works in any of the project's o-minimal structures. -/
theorem OMinStructure.definableFiberClosure (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) : S.Definable (fiberClosure A) := by
  classical
  let P := (Rn m × ℝ) × (ℝ × ℝ)
  let l := Fin.natAdd (m + 1) (0 : Fin 2)
  let u := Fin.natAdd (m + 1) (1 : Fin 2)
  let t := Fin.castAdd 2 (Fin.last m)
  have hwindow : DefinableSetOf S.Definable {p : P | p.1.2 ∈ Set.Ioo p.2.1 p.2.2} :=
    S.definable_inter (S.definable_lt_coordinates l t) (S.definable_lt_coordinates t u)
  have hx : S.DefinableMap (Set.univ : Set (P × ℝ)) (fun w => w.1.1.1) :=
    S.definableMap_coordinateEmbedding
      (((Fin.castAddEmb 1).trans (Fin.castAddEmb 2)).trans (Fin.castAddEmb 1)) S.definable_univ
  have hs : S.DefinableMap (Set.univ : Set (P × ℝ)) (fun w => w.2) :=
    S.definableCoordinateEval (Fin.last (m + 1 + 2))
  have hfib : DefinableSetOf S.Definable {w : P × ℝ | w.2 ∈ realFiber A w.1.1.1} := by
    have h := S.definable_preimageOn (S.definableMap_prodMk hx hs) (definable_realFiberRelation hA)
    simpa only [Set.mem_univ, true_and] using h
  have hint : DefinableSetOf S.Definable {w : P × ℝ | w.2 ∈ Set.Ioo w.1.2.1 w.1.2.2} :=
    S.definable_inter (S.definable_lt_coordinates (Fin.castAdd 1 l) (Fin.last _))
      (S.definable_lt_coordinates (Fin.last _) (Fin.castAdd 1 u))
  have hhit : DefinableSetOf S.Definable
      {p : P | ∃ s ∈ realFiber A p.1.1, s ∈ Set.Ioo p.2.1 p.2.2} :=
    S.definable_existsLast (S.definable_inter hfib hint)
  have hmiss : DefinableSetOf S.Definable {p : Rn m × ℝ | ∃ w : ℝ × ℝ,
      p.2 ∈ Set.Ioo w.1 w.2 ∧ ¬ ∃ s ∈ realFiber A p.1, s ∈ Set.Ioo w.1 w.2} :=
    S.definable_existsLast (S.definable_inter hwindow (S.definable_compl hhit))
  convert S.definable_compl hmiss using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
  change p.2 ∈ closure (realFiber A p.1) ↔ ¬ ∃ w : ℝ × ℝ,
    p.2 ∈ Set.Ioo w.1 w.2 ∧ ¬ ∃ s ∈ realFiber A p.1, s ∈ Set.Ioo w.1 w.2
  rw [mem_closure_iff_nhds_basis (nhds_basis_Ioo p.2)]
  constructor
  · rintro h ⟨w, hw, hnone⟩
    exact hnone (h w hw)
  · intro h w hw
    by_contra hn
    exact h ⟨w, hw, hn⟩

/-- The real boundary points of each individual fiber, assembled over the original base. -/
def fiberFrontier {m : ℕ} (A : Set (Rn (m + 1))) : Set (Rn (m + 1)) :=
  fiberClosure A ∩ fiberClosure Aᶜ

@[simp] theorem fin_append_mem_fiberFrontier {m : ℕ} {A : Set (Rn (m + 1))} {x : Rn m} {t : ℝ} :
    Fin.append x (scalarToRn1 t) ∈ fiberFrontier A ↔ t ∈ frontier (realFiber A x) := by
  rw [fiberFrontier, Set.mem_inter_iff, fin_append_mem_fiberClosure, fin_append_mem_fiberClosure,
    frontier_eq_closure_inter_closure]
  rfl

theorem OMinStructure.definableFiberFrontier (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) : S.Definable (fiberFrontier A) :=
  S.definable_inter (S.definableFiberClosure hA) (S.definableFiberClosure (S.definable_compl hA))

theorem OMinStructure.finiteFiberFrontier (S : OMinStructure) {m : ℕ} {A : Set (Rn (m + 1))}
    (hA : S.Definable A) (x : Rn m) : (realFiber (fiberFrontier A) x).Finite := by
  have he : realFiber (fiberFrontier A) x = frontier (realFiber A x) := by
    ext t
    exact fin_append_mem_fiberFrontier
  rw [he]
  exact S.finiteFrontierReal (S.definableRealFiber hA x)

end LeanOMIN
