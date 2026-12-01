import LeanOMIN.Chapter3.CellFibers
import LeanOMIN.Chapter3.DefinableChoice
import LeanOMIN.Chapter3.DefinableInvariance
import LeanOMIN.Chapter3.DimensionValue
import LeanOMIN.Ominimal.Topology

open Set Filter
open scoped Topology

namespace LeanOMIN

/-- The family obtained by closing each coordinate fiber separately. -/
def fiberwiseClosure {m n : ℕ} (A : Set (Rn (m + n))) : Set (Rn (m + n)) :=
  {z | (splitAtEquiv m n z).2 ∈ closure (coordinateFiber (splitAtEquiv m n z).1 A)}

@[simp] theorem fin_append_mem_fiberwiseClosure {m n : ℕ}
    {A : Set (Rn (m + n))} {x : Rn m} {y : Rn n} :
    Fin.append x y ∈ fiberwiseClosure A ↔ y ∈ closure (coordinateFiber x A) := by
  simp [fiberwiseClosure]

@[simp] theorem coordinateFiber_fiberwiseClosure {m n : ℕ} (A : Set (Rn (m + n))) (x : Rn m) :
    coordinateFiber x (fiberwiseClosure A) = closure (coordinateFiber x A) := by
  ext y
  exact fin_append_mem_fiberwiseClosure

/-- Closing a fixed fiber gives a subset of the corresponding fiber of the closure. -/
theorem closure_coordinateFiber_subset {m n : ℕ} (A : Set (Rn (m + n))) (x : Rn m) :
    closure (coordinateFiber x A) ⊆ coordinateFiber x (closure A) :=
  ((Fin.appendHomeomorph m n).continuous.comp
    (continuous_const.prodMk continuous_id)).closure_preimage_subset A

theorem fiberwiseClosure_subset_closure {m n : ℕ} (A : Set (Rn (m + n))) :
    fiberwiseClosure A ⊆ closure A := by
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitAtEquiv m n).symm.surjective z
  rw [splitAtEquiv_symm_apply] at hz ⊢
  exact closure_coordinateFiber_subset A x (fin_append_mem_fiberwiseClosure.mp hz)

/-- The base points where closure and taking the coordinate fiber disagree. -/
def fiberClosureDiscrepancy {m n : ℕ} (A : Set (Rn (m + n))) : Set (Rn m) :=
  {x | coordinateFiber x (closure A) ≠ closure (coordinateFiber x A)}

theorem fiberClosureDiscrepancy_eq_projection {m n : ℕ} (A : Set (Rn (m + n))) :
    fiberClosureDiscrepancy A = prefixProjection m n (closure A \ fiberwiseClosure A) := by
  ext x
  change _ ≠ _ ↔ ∃ y, Fin.append x y ∈ closure A \ fiberwiseClosure A
  constructor
  · intro h
    by_contra hn
    apply h
    refine subset_antisymm ?_ (closure_coordinateFiber_subset A x)
    intro y hy
    by_contra hy'
    exact hn ⟨y, hy, fun hmem => hy' (fin_append_mem_fiberwiseClosure.mp hmem)⟩
  · rintro ⟨y, hy, hy'⟩ h
    exact hy' (fin_append_mem_fiberwiseClosure.mpr (h ▸ hy))

namespace OMinStructure

private theorem definable_append_relation (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    DefinableSetOf S.Definable {p : Rn m × Rn n | Fin.append p.1 p.2 ∈ A} := by
  change S.Definable (encodeSet (Rn m × Rn n) _)
  convert hA using 1
  ext z
  change Fin.append (splitAtEquiv m n z).1 (splitAtEquiv m n z).2 ∈ A ↔ z ∈ A
  rw [← splitAtEquiv_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

private theorem definable_missingFiberRadius (S : OMinStructure) [DefinableRealField S] {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    DefinableSetOf S.Definable {p : (Rn m × Rn n) × ℝ |
      0 < p.2 ∧ ¬ ∃ v ∈ coordinateFiber p.1.1 A, dist v p.1.2 < p.2} := by
  let T := ((Rn m × Rn n) × ℝ) × Rn n
  let x (p : T) := p.1.1.1
  let y (p : T) := p.1.1.2
  let r (p : T) := p.1.2
  let w (p : T) := p.2
  have hx : S.DefinableMap (univ : Set T) x :=
    S.definableMap_coordinateEmbedding
      (((Fin.castAddEmb n).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb n)) S.definable_univ
  have hy : S.DefinableMap (univ : Set T) y :=
    S.definableMap_coordinateEmbedding
      (((Fin.natAddEmb m).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb n)) S.definable_univ
  have hr : S.DefinableMap (univ : Set T) r :=
    S.definableCoordinateEval (Fin.castAdd n (Fin.last (m + n)))
  have hw : S.DefinableMap (univ : Set T) w :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (m + n + 1)) S.definable_univ
  have hmem := S.definable_preimageOn (S.definableMap_prodMk hx hw) (S.definable_append_relation hA)
  have hnear := S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hy hr) hw)
    (B := {p : (Rn n × ℝ) × Rn n | dist p.2 p.1.1 < p.1.2}) (S.definableVariableBallRelation n)
  have hhit : DefinableSetOf S.Definable
      {p : T | w p ∈ coordinateFiber (x p) A ∧ dist (w p) (y p) < r p} := by
    simpa only [coordinateFiber, mem_univ, true_and] using S.definable_inter hmem hnear
  have hInhabited : DefinableSetOf S.Definable
      {p : (Rn m × Rn n) × ℝ | ∃ v ∈ coordinateFiber p.1.1 A, dist v p.1.2 < p.2} :=
    S.definable_existsLast hhit
  have hPos : DefinableSetOf S.Definable {p : (Rn m × Rn n) × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb (m + n)) (S.definableIoi 0)
  exact S.definable_inter hPos (S.definable_compl hInhabited)

/-- Fiberwise closure of a definable family is jointly definable in base and fiber coordinates. -/
theorem definableFiberwiseClosure (S : OMinStructure) [DefinableRealField S] {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) : S.Definable (fiberwiseClosure A) := by
  have hMiss : DefinableSetOf S.Definable
      {p : Rn m × Rn n | ∃ r > 0, ¬ ∃ v ∈ coordinateFiber p.1 A, dist v p.2 < r} :=
    S.definable_existsLast (S.definable_missingFiberRadius hA)
  convert S.definable_compl hMiss using 1
  ext z
  let p := splitAtEquiv m n z
  change p.2 ∈ closure (coordinateFiber p.1 A) ↔
    ¬ ∃ r > 0, ¬ ∃ v ∈ coordinateFiber p.1 A, dist v p.2 < r
  rw [Metric.mem_closure_iff]
  push Not
  simp only [dist_comm p.2]

/-- The base points where closure and taking the coordinate fiber disagree form a definable set. -/
theorem definableFiberClosureDiscrepancy (S : OMinStructure) [DefinableRealField S] {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) : S.Definable (fiberClosureDiscrepancy A) := by
  rw [fiberClosureDiscrepancy_eq_projection]
  exact S.definable_projection (S.definable_inter (S.definableClosure hA)
    (S.definable_compl (S.definableFiberwiseClosure hA)))

/-- Coste 3.21. Outside a definable set with empty interior in the base, fiberwise
closure and taking the fiber of the closure agree. -/
theorem interior_fiberClosureDiscrepancy_eq_empty (S : OMinStructure) [DefinableRealField S]
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) :
    interior (fiberClosureDiscrepancy A) = ∅ := by
  by_contra hInterior
  have hInterior' : (interior (fiberClosureDiscrepancy A)).Nonempty :=
    nonempty_iff_ne_empty.mpr hInterior
  let W : Set (Rn (m + (n + 1))) :=
    rawProdSet (m + n) 1 (closure A) univ ∩
      encodeSet ((Rn m × Rn n) × ℝ) {p |
        0 < p.2 ∧ ¬ ∃ v ∈ coordinateFiber p.1.1 A, dist v p.1.2 < p.2}
  have hW : S.Definable W := S.definable_inter
    (S.definable_prod (S.definableClosure hA) S.definable_univ) (S.definable_missingFiberRadius hA)
  have hWitness (x : Rn m) (y : Rn n) (r : ℝ) :
      Fin.append x (Fin.append y (scalarToRn1 r)) ∈ W ↔
      Fin.append x y ∈ closure A ∧ 0 < r ∧ ¬ ∃ v ∈ coordinateFiber x A, dist v y < r := by
    have hAppend : Fin.append (Fin.append x y) (scalarToRn1 r) =
        Fin.append x (Fin.append y (scalarToRn1 r)) := by
      simpa using Fin.append_assoc x y (scalarToRn1 r)
    rw [← hAppend]
    let z := Fin.append (Fin.append x y) (scalarToRn1 r)
    let p := splitAtEquiv (m + n) 1 z
    let q := splitAtEquiv m n p.1
    change (z ∈ rawProdSet (m + n) 1 (closure A) univ ∧
        0 < rn1ToScalar p.2 ∧ ¬ ∃ v ∈ coordinateFiber q.1 A, dist v q.2 < rn1ToScalar p.2) ↔ _
    simp only [p, q, z, mem_rawProdSet, splitAtEquiv_fin_append, mem_univ, and_true,
      rn1ToScalar_scalarToRn1]
  have hProjection : fiberClosureDiscrepancy A = prefixProjection m (n + 1) W := by
    rw [fiberClosureDiscrepancy_eq_projection]
    ext x
    constructor
    · rintro ⟨y, hy, hy'⟩
      rw [fin_append_mem_fiberwiseClosure, Metric.mem_closure_iff] at hy'
      push Not at hy'
      obtain ⟨r, hr, hAvoid⟩ := hy'
      refine ⟨Fin.append y (scalarToRn1 r), (hWitness x y r).mpr ⟨hy, hr, ?_⟩⟩
      rintro ⟨v, hv, hdist⟩
      exact (not_lt_of_ge (hAvoid v hv)) (by simpa only [dist_comm y] using hdist)
    · rintro ⟨v, hv⟩
      obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective v
      rw [splitAtEquiv_symm_apply, ← scalarToRn1_rn1ToScalar t] at hv
      obtain ⟨hy, hr, hAvoid⟩ := (hWitness x y (rn1ToScalar t)).mp hv
      refine ⟨y, hy, ?_⟩
      rw [fin_append_mem_fiberwiseClosure, Metric.mem_closure_iff]
      intro h
      exact hAvoid (by simpa only [dist_comm y] using h (rn1ToScalar t) hr)
  obtain ⟨f, hf, hMaps⟩ := S.definableChoice_of_cellDecomposition hW
  rw [← hProjection] at hf hMaps
  obtain ⟨D, hAdapt, hCells, hCont⟩ := S.cellDecomposition_refined_definableMap
    (S.chapter2 m).2.2.1 (S.hasRecursivePiecewiseContinuity m) [] (by simp)
    (S.definableFiberClosureDiscrepancy hA) hf
  obtain ⟨x, hx, C, hC, hDim, hxC⟩ := dense_iff_inter_open.mp
    (D.dense_fullDimension hCells) _ isOpen_interior hInterior'
  have hOpen : IsOpen C.carrier := (hCells C hC).isOpen_iff_dimension_eq.mpr hDim
  have hCsub : C.carrier ⊆ fiberClosureDiscrepancy A :=
    (hAdapt _ List.mem_cons_self C hC).resolve_right (fun h => disjoint_left.mp h hxC (interior_subset hx))
  let e := Fin.appendHomeomorph (X := ℝ) n 1
  let center (u : Rn m) := (e.symm (f u)).1
  let radius (u : Rn m) := rn1ToScalar (e.symm (f u)).2
  have hSel (u : Rn m) (hu : u ∈ C.carrier) :
      Fin.append u (center u) ∈ closure A ∧ 0 < radius u ∧
        ¬ ∃ v ∈ coordinateFiber u A, dist v (center u) < radius u := by
    have he : Fin.append (center u) (scalarToRn1 (radius u)) = f u := by
      rw [scalarToRn1_rn1ToScalar]
      exact e.apply_symm_apply (f u)
    apply (hWitness u (center u) (radius u)).mp
    rw [he]
    exact hMaps (hCsub hu)
  have hfc := (hCont C hC hCsub x hxC).continuousAt (hOpen.mem_nhds hxC)
  have hCenter : ContinuousAt center x := e.symm.continuous.fst.continuousAt.comp hfc
  have hRadius : ContinuousAt radius x :=
    ((continuous_apply (0 : Fin 1)).comp e.symm.continuous.snd).continuousAt.comp hfc
  let E := Fin.appendHomeomorph (X := ℝ) m n
  let z := E (x, center x)
  have hBase : (E.symm z).1 = x := congrArg Prod.fst (E.symm_apply_apply _)
  have hFiber : (E.symm z).2 = center x := congrArg Prod.snd (E.symm_apply_apply _)
  have hcz : z ∈ closure A := (hSel x hxC).1
  have hBaseCont : ContinuousAt (fun w => (E.symm w).1) z := E.symm.continuous.fst.continuousAt
  have hNear : ∀ᶠ w in 𝓝 z, dist (E.symm w).2 (center (E.symm w).1) < radius (E.symm w).1 := by
    have hc : ContinuousAt (fun w => center (E.symm w).1) z :=
      hCenter.comp_of_eq hBaseCont hBase
    have hr : ContinuousAt (fun w => radius (E.symm w).1) z :=
      hRadius.comp_of_eq hBaseCont hBase
    apply (E.symm.continuous.snd.continuousAt.dist hc).eventually_lt hr
    simpa only [hBase, hFiber, dist_self] using (hSel x hxC).2.1
  have hBaseN : ∀ᶠ w in 𝓝 z, (E.symm w).1 ∈ C.carrier := by
    apply hBaseCont.preimage_mem_nhds
    rw [hBase]
    exact hOpen.mem_nhds hxC
  obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.mp hcz _ (hBaseN.and hNear)
  exact (hSel _ hw.1).2.2 ⟨(E.symm w).2, by
    change E ((E.symm w).1, (E.symm w).2) ∈ A
    simpa only [Prod.mk.eta, Homeomorph.apply_symm_apply] using hwA, hw.2⟩

/-- Coste 3.21. The base locus where fiberwise and ambient closure disagree has
dimension strictly smaller than the ambient dimension of the base. -/
theorem dim_fiberClosureDiscrepancy_lt (S : OMinStructure) [DefinableRealField S]
    {m n : ℕ} {A : Set (Rn (m + n))} (hA : S.Definable A) :
    S.dim (fiberClosureDiscrepancy A) < (m : WithBot ℕ) :=
  (S.dim_lt_ambient_iff (S.definableFiberClosureDiscrepancy hA)).mpr
    (S.interior_fiberClosureDiscrepancy_eq_empty hA)

end OMinStructure

end LeanOMIN
