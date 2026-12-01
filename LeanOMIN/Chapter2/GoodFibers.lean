import LeanOMIN.Chapter2.UniformFiniteness

open Set

namespace LeanOMIN

/-- The cardinality of the finite fiber of `A` over `x`, given by `Nat.card`. -/
noncomputable def fiberCard {m : ℕ} (A : Set (Rn (m + 1))) (x : Rn m) : ℕ :=
  Nat.card {t : ℝ // Fin.append x (scalarToRn1 t) ∈ A}

/-- For a finite-fiber family, a good point has an open neighborhood of constant
fiber size on which all its ordered fiber functions are continuous. -/
def goodFiberLocus {m : ℕ} (A : Set (Rn (m + 1))) : Set (Rn m) :=
  {x | ∃ U : Set (Rn m), IsOpen U ∧ x ∈ U ∧
    (∀ y ∈ U, fiberCard A y = fiberCard A x) ∧
    ∀ k < fiberCard A x, ContinuousOn (orderedFiberFunction A k) U}

private theorem isOpen_goodFiberLocus_card {m : ℕ} (A : Set (Rn (m + 1))) (P : ℕ → Prop) :
    IsOpen {x | x ∈ goodFiberLocus A ∧ P (fiberCard A x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨U, hU, hx, hc, hcont⟩, hp⟩
  apply Filter.mem_of_superset (hU.mem_nhds hx)
  intro y hy
  have heq := hc y hy
  refine ⟨⟨U, hU, hy, ?_, ?_⟩, by simpa only [heq] using hp⟩
  · intro z hz
    exact (hc z hz).trans heq.symm
  · simpa only [heq] using hcont

theorem isOpen_goodFiberLocus {m : ℕ} (A : Set (Rn (m + 1))) :
    IsOpen (goodFiberLocus A) := by
  simpa only [and_true, Set.setOf_mem_eq] using isOpen_goodFiberLocus_card A (fun _ => True)

/-- On each connected subset of the good locus, the fibers all have the same size. -/
theorem fiberCard_eq_of_isPreconnected_subset_good {m : ℕ} {A : Set (Rn (m + 1))}
    {C : Set (Rn m)} (hC : IsPreconnected C) (hgood : C ⊆ goodFiberLocus A)
    {x y : Rn m} (hx : x ∈ C) (hy : y ∈ C) :
    fiberCard A y = fiberCard A x := by
  let U : Set (Rn m) := {z | z ∈ goodFiberLocus A ∧ fiberCard A z = fiberCard A x}
  let V : Set (Rn m) := {z | z ∈ goodFiberLocus A ∧ fiberCard A z ≠ fiberCard A x}
  have hU : IsOpen U := isOpen_goodFiberLocus_card A (fun k => k = fiberCard A x)
  have hV : IsOpen V := isOpen_goodFiberLocus_card A (fun k => k ≠ fiberCard A x)
  have hdis : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv => hv.2 hu.2
  have hcover : C ⊆ U ∪ V := by
    intro z hz
    rcases eq_or_ne (fiberCard A z) (fiberCard A x) with heq | hne
    · exact Or.inl ⟨hgood hz, heq⟩
    · exact Or.inr ⟨hgood hz, hne⟩
  rcases hC.subset_or_subset hU hV hdis hcover with hsub | hsub
  · exact (hsub hy).2
  · exact ((hsub hx).2 rfl).elim

theorem fin_append_mem_iff_exists_orderedFiberFunction {m : ℕ} {A : Set (Rn (m + 1))}
    {x : Rn m} {t : ℝ} (hfin : Finite {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A}) :
    Fin.append x (scalarToRn1 t) ∈ A ↔
      ∃ k < fiberCard A x, t = orderedFiberFunction A k x := by
  constructor
  · intro ht
    let k := Nat.card {y : ℝ // Fin.append x (scalarToRn1 y) ∈ A ∧ y < t}
    have htRank := (fin_append_mem_orderedFiberGraph_iff_card (k := k) hfin).mpr ⟨ht, rfl⟩
    have hx : x ∈ orderedFiberDomain A k := ⟨scalarToRn1 t, htRank⟩
    exact ⟨k, (mem_orderedFiberDomain_iff_card hfin).mp hx,
      orderedFiberGraph_unique hfin htRank (orderedFiberFunction_mem_graph hx)⟩
  · rintro ⟨k, hk, rfl⟩
    have hx := (mem_orderedFiberDomain_iff_card hfin (k := k)).mpr hk
    exact (orderedFiberFunction_mem_graph hx).1

end LeanOMIN
