import LeanOMIN.Chapter2.Chapter2Induction

open Set

namespace LeanOMIN

private def selectorDomains {Def : ∀ {d : ℕ}, Set (Rn d) → Prop} {m n : ℕ}
    (cells : List (SplitCellOf Def m n)) : Set (Rn m) :=
  {x | ∃ c ∈ cells, x ∈ c.domain}

/-- Glue the selectors of the listed cells, giving the first eligible cell priority wherever
their domains overlap. -/
private theorem glueSplitSelectors {S : OMinStructure} {m n : ℕ} {A : Set (Rn (m + n))}
    (cells : List (SplitCellOf S.Definable m n)) (hsub : ∀ c ∈ cells, c.core.carrier ⊆ A) :
    S.Definable (selectorDomains cells) ∧ ∃ f : Rn m → Rn n,
      S.DefinableMap (selectorDomains cells) f ∧
      MapsTo (fun x => Fin.append x (f x)) (selectorDomains cells) A := by
  induction cells with
  | nil =>
    have he : selectorDomains ([] : List (SplitCellOf S.Definable m n)) = ∅ := by
      ext x
      simp [selectorDomains]
    rw [he]
    exact ⟨S.definable_empty, fun _ => 0, S.definable_const _ _ S.definable_empty,
      fun _ hx => hx.elim⟩
  | cons c cs ih =>
    obtain ⟨hU, f, hf, hsel⟩ := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
    let U := selectorDomains cs
    have he : selectorDomains (c :: cs) = c.domain ∪ U := by
      ext x
      simp [selectorDomains, U]
    rw [he]
    have hd : S.Definable (U \ c.domain) :=
      S.definable_inter hU (S.definable_compl c.domain_definable)
    have hdis : Disjoint c.domain (U \ c.domain) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
    have hcover : c.domain ∪ (U \ c.domain) = c.domain ∪ U := by
      ext x
      by_cases hx : x ∈ c.domain <;> simp [hx]
    refine ⟨S.definable_union c.domain_definable hU, piecewiseOn c.domain c.selector f, ?_, ?_⟩
    · rw [← hcover]
      exact S.definable_piecewise hdis c.domain_definable hd c.selector_definable
        (S.definable_restrict (fun _ hx => hx.1) hd hf)
    · intro x hx
      change Fin.append x (piecewiseOn c.domain c.selector f x) ∈ A
      by_cases hc : x ∈ c.domain
      · rw [piecewiseOn_of_mem hc]
        exact hsub c List.mem_cons_self (c.selector_mem hc)
      · rw [piecewiseOn_of_not_mem hc]
        exact hsel (hx.resolve_left hc)

namespace OMinStructure

/-- A split decomposition adapted to `A` supplies definable choice on the projection of `A`. -/
theorem definableChoice_of_splitCdcd (S : OMinStructure) {m n : ℕ} {A : Set (Rn (m + n))}
    (D : SplitCdcdOf S.Definable m n) (hadapt : D.AdaptedTo [A]) :
    ∃ f : Rn m → Rn n, S.DefinableMap (prefixProjection m n A) f ∧
      MapsTo (fun x => Fin.append x (f x)) (prefixProjection m n A) A := by
  classical
  let cells := D.cells.filter fun c => decide (c.core.carrier ⊆ A)
  have hsub {c : SplitCellOf S.Definable m n} (hc : c ∈ cells) : c.core.carrier ⊆ A :=
    of_decide_eq_true (List.mem_filter.mp hc).2
  have he : selectorDomains cells = prefixProjection m n A := by
    ext x
    constructor
    · rintro ⟨c, hc, hx⟩
      exact ⟨c.selector x, hsub hc (c.selector_mem hx)⟩
    · rintro ⟨y, hy⟩
      obtain ⟨c, hc, hz⟩ := D.cover (Fin.append x y)
      have hcore : c.core ∈ D.toCdcd.cells := List.mem_map.mpr ⟨c, hc, rfl⟩
      rcases hadapt A (by simp) c.core hcore with hinc | hdis
      · exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hinc⟩,
          (c.domain_eq_projection x).mpr ⟨y, hz⟩⟩
      · exact (Set.disjoint_left.mp hdis hz hy).elim
  rw [← he]
  exact (glueSplitSelectors cells fun _ hc => hsub hc).2

/-- Coste 3.1 follows from the split cell decomposition theorem. -/
theorem definableChoice_of_cellDecomposition (S : OMinStructure) {m n : ℕ}
    {A : Set (Rn (m + n))} (hA : S.Definable A) :
    ∃ f : Rn m → Rn n, S.DefinableMap (prefixProjection m n A) f ∧
      MapsTo (fun x => Fin.append x (f x)) (prefixProjection m n A) A := by
  obtain ⟨D, hadapt, _⟩ :=
    S.cellDecomposition_of_definableRealField (m := m) (n := n) [A] (by simpa using hA)
  exact S.definableChoice_of_splitCdcd D hadapt

/-- Definable choice on a prescribed definable parameter set, with both
parameter and witness written in their native encoded types. -/
theorem definableChoiceOn (S : OMinStructure) {α β : Type} [RnEncoding α] [RnEncoding β]
    {A : Set α} {R : Set (α × β)} (hA : DefinableSetOf S.Definable A)
    (hR : DefinableSetOf S.Definable R) (hExists : ∀ x ∈ A, ∃ y, (x, y) ∈ R) :
    ∃ f : α → β, S.DefinableMap A f ∧ ∀ x ∈ A, (x, f x) ∈ R := by
  let m := RnEncoding.dim α
  let n := RnEncoding.dim β
  let e := RnEncoding.equiv (α := α)
  let h := RnEncoding.equiv (α := β)
  let B := encodeSet (α × β) R
  have hB : S.Definable B := hR
  have hAppend (x : α) (y : β) : Fin.append (e x) (h y) ∈ B ↔ (x, y) ∈ R := by
    change (e.symm (splitAtEquiv m n (Fin.append (e x) (h y))).1,
      h.symm (splitAtEquiv m n (Fin.append (e x) (h y))).2) ∈ R ↔ _
    simp
  obtain ⟨g, hg, hMaps⟩ := S.definableChoice_of_cellDecomposition hB
  have hSub : encodeSet α A ⊆ prefixProjection m n B := by
    intro z hz
    obtain ⟨y, hy⟩ := hExists (e.symm z) hz
    refine ⟨h y, ?_⟩
    simpa only [Equiv.apply_symm_apply] using (hAppend (e.symm z) y).mpr hy
  let f (x : α) := h.symm (g (e x))
  have hDef := S.definable_restrict hSub hA hg
  change S.Definable (encodeSet (Rn m × Rn n) (rawGraph (encodeSet α A) g)) at hDef
  refine ⟨f, ?_, ?_⟩
  · change S.Definable (encodeSet (α × β) (rawGraph A f))
    convert hDef using 1
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (RnEncoding.equiv (α := α × β)).surjective z
    have hLeft : RnEncoding.equiv (α := α × β) (x, y) ∈ encodeSet (α × β) (rawGraph A f) ↔
        x ∈ A ∧ y = f x := by
      change (RnEncoding.equiv (α := α × β)).symm (RnEncoding.equiv (x, y)) ∈ rawGraph A f ↔ _
      rw [Equiv.symm_apply_apply]
      rfl
    have hEncode : RnEncoding.equiv (α := α × β) (x, y) = Fin.append (e x) (h y) := by
      exact splitAtEquiv_symm_apply _ _
    rw [hLeft, hEncode]
    change (x ∈ A ∧ y = f x) ↔
      (e.symm (splitAtEquiv m n (Fin.append (e x) (h y))).1 ∈ A ∧
        (splitAtEquiv m n (Fin.append (e x) (h y))).2 =
          g (splitAtEquiv m n (Fin.append (e x) (h y))).1)
    simp only [splitAtEquiv_fin_append, Equiv.symm_apply_apply]
    exact and_congr_right (fun _ => ⟨fun hy => by rw [hy]; exact h.apply_symm_apply _,
      fun hy => h.injective (by simpa only [f, Equiv.apply_symm_apply] using hy)⟩)
  · intro x hx
    have hz : e x ∈ encodeSet α A := by
      change e.symm (e x) ∈ A
      simpa only [Equiv.symm_apply_apply] using hx
    apply (hAppend x (f x)).mp
    simpa only [f, Equiv.apply_symm_apply] using hMaps (hSub hz)

end OMinStructure

end LeanOMIN
