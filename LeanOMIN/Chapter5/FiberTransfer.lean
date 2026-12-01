import LeanOMIN.Chapter5.GenericFibers

/-!
# Transfer for definable families of formulas

Definable relations are the atoms. Negation, conjunction and existential
quantification suffice for Coste's fiber formulas. Equality of generic
fibers is equivalent to equality of the real fibers on a large set.
-/

open Set Filter

namespace LeanOMIN

theorem OMinStructure.exists_definable_witness_eventually (S : OMinStructure)
    {m : ℕ} {l : Filter (Rn m)} {β : Type} [RnEncoding β] [Zero β]
    {X : Set (Rn m × β)} (hX : DefinableSetOf S.Definable X)
    (hNear : ∀ᶠ t in l, ∃ u, (t, u) ∈ X) :
    ∃ (f : Rn m → β) (_ : S.DefinableMap univ f), ∀ᶠ t in l, (t, f t) ∈ X := by
  let A : Set (Rn m) := {t | ∃ u, (t, u) ∈ X}
  have hA : S.Definable A := S.definable_existsLast (P := fun t u => (t, u) ∈ X) hX
  obtain ⟨g, hg, hG⟩ := S.definableChoiceOn (A := A) hA hX (fun _ ht => ht)
  let f := piecewiseOn A g (fun _ => 0)
  have hf : S.DefinableMap univ f := OMinStructure.definableMap_zeroExtend hA hg
  refine ⟨f, hf, ?_⟩
  filter_upwards [hNear] with t ht
  rw [show f t = g t from piecewiseOn_of_mem ht]
  exact hG t ht

namespace DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {l : Filter (Rn m)}

theorem genericFiber_nonempty_iff {X : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) :
    (genericFiber S l X).Nonempty ↔ ∀ᶠ t in l, ∃ u, (t, u) ∈ X := by
  constructor
  · rintro ⟨p, f, hf, rfl, hF⟩
    exact hF.mono (fun t ht => ⟨f t, ht⟩)
  · intro hNear
    obtain ⟨f, hf, hF⟩ := S.exists_definable_witness_eventually hX hNear
    exact ⟨vectorOfFun f hf, (vectorOfFun_mem_genericFiber_iff hf).mpr hF⟩

variable [DecidesDefinable S l]

/-- Inclusion of generic fibers is equivalent to inclusion of real fibers
on a large set of parameters. -/
theorem genericFiber_subset_iff_eventually {X Y : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y) :
    genericFiber S l X ⊆ genericFiber S l Y ↔
      ∀ᶠ t in l, ∀ u, (t, u) ∈ X → (t, u) ∈ Y := by
  constructor
  · intro hSub
    let Z := X ∩ Yᶜ
    have hC : DefinableSetOf S.Definable Yᶜ := S.definable_compl hY
    have hZ : DefinableSetOf S.Definable Z := S.definable_inter hX hC
    have hEmpty : ¬ (genericFiber S l Z).Nonempty := by
      change ¬ (genericFiber S l (X ∩ Yᶜ)).Nonempty
      rw [genericFiber_inter, genericFiber_compl hY]
      rintro ⟨u, hU, hNot⟩
      exact hNot (hSub hU)
    have hAny : S.Definable {t : Rn m | ∃ u, (t, u) ∈ Z} :=
      S.definable_existsLast (P := fun t u => (t, u) ∈ Z) hZ
    have hNone : ∀ᶠ t in l, ¬ ∃ u, (t, u) ∈ Z :=
      (DecidesDefinable.compl_mem_iff hAny).mpr (fun h => hEmpty ((genericFiber_nonempty_iff hZ).mpr h))
    filter_upwards [hNone] with t ht u hu
    by_contra hn
    exact ht ⟨u, hu, hn⟩
  · intro hNear p hp
    obtain ⟨f, hf, rfl⟩ := exists_vectorRep p
    rw [vectorOfFun_mem_genericFiber_iff] at hp ⊢
    filter_upwards [hNear, hp] with t ht hx
    exact ht (f t) hx

/-- Equality of generic fibers is equivalent to equality of real fibers
on a large set of parameters. -/
theorem genericFiber_eq_iff_eventually {X Y : Set (Rn m × Rn n)}
    (hX : DefinableSetOf S.Definable X) (hY : DefinableSetOf S.Definable Y) :
    genericFiber S l X = genericFiber S l Y ↔
      ∀ᶠ t in l, ∀ u, (t, u) ∈ X ↔ (t, u) ∈ Y := by
  rw [Subset.antisymm_iff, genericFiber_subset_iff_eventually hX hY,
    genericFiber_subset_iff_eventually hY hX, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ => ⟨
    fun h u => ⟨h.1 u, h.2 u⟩,
    fun h => ⟨fun u => (h u).mp, fun u => (h u).mpr⟩⟩)

end DefinableGerm

/-- Definable families of formulas with a prescribed number of free
coordinates. The existential quantifier binds the final block. -/
inductive FiberFormula (S : OMinStructure) (m : ℕ) : ℕ → Type where
  | atom {n} (X : Set (Rn m × Rn n)) (hX : DefinableSetOf S.Definable X) : FiberFormula S m n
  | neg {n} (φ : FiberFormula S m n) : FiberFormula S m n
  | conj {n} (φ ψ : FiberFormula S m n) : FiberFormula S m n
  | ex {n k} (φ : FiberFormula S m (n + k)) : FiberFormula S m n

namespace FiberFormula

open DefinableGerm

variable {S : OMinStructure} {m n : ℕ} {l : Filter (Rn m)}

/-- The definable family obtained by evaluating a formula in the real fibers. -/
def family : {n : ℕ} → FiberFormula S m n → Set (Rn m × Rn n)
  | _, .atom X _ => X
  | _, .neg φ => (family φ)ᶜ
  | _, .conj φ ψ => family φ ∩ family ψ
  | _, .ex φ => genericFiberPrefix (family φ)

theorem definable_family (φ : FiberFormula S m n) :
    DefinableSetOf S.Definable φ.family := by
  induction φ with
  | atom _ hX => exact hX
  | neg _ hφ => exact S.definable_compl hφ
  | conj _ _ hφ hψ => exact S.definable_inter hφ hψ
  | ex _ hφ => exact definable_genericFiberPrefix hφ

/-- Evaluate a formula in the ordered field of germs using the generic
fiber for each atomic relation. -/
def holds (l : Filter (Rn m)) : {n : ℕ} → FiberFormula S m n → (Fin n → DefinableGerm S l) → Prop
  | _, .atom X _, p => p ∈ genericFiber S l X
  | _, .neg φ, p => ¬ holds l φ p
  | _, .conj φ ψ, p => holds l φ p ∧ holds l ψ p
  | _, .ex φ, p => ∃ q, holds l φ (Fin.append p q)

variable [DecidesDefinable S l]

theorem mem_genericFiber_family_iff (φ : FiberFormula S m n) (p : Fin n → DefinableGerm S l) :
    p ∈ genericFiber S l φ.family ↔ φ.holds l p := by
  induction φ with
  | atom _ _ => rfl
  | neg φ ih =>
      simp only [family, genericFiber_compl φ.definable_family, mem_compl_iff, holds, ih]
  | conj φ ψ ihφ ihψ =>
      simp only [family, genericFiber_inter, mem_inter_iff, holds, ihφ, ihψ]
  | ex φ ih =>
      simp only [family, mem_genericFiberPrefix_iff φ.definable_family, holds, ih]

/-- Coste 5.9. A definable set agrees with a fiber formula in the generic
fiber exactly when its real fibers agree with the formula eventually. -/
theorem genericFiber_eq_holds_iff_eventually (φ : FiberFormula S m n)
    {X : Set (Rn m × Rn n)} (hX : DefinableSetOf S.Definable X) :
    genericFiber S l X = {p | φ.holds l p} ↔
      ∀ᶠ t in l, ∀ u, (t, u) ∈ X ↔ (t, u) ∈ φ.family := by
  have he : {p | φ.holds l p} = genericFiber S l φ.family :=
    Set.ext fun p => (mem_genericFiber_family_iff φ p).symm
  rw [he, genericFiber_eq_iff_eventually hX φ.definable_family]

theorem holds_vectorOfFun_iff_eventually (φ : FiberFormula S m n)
    {f : Rn m → Rn n} (hf : S.DefinableMap univ f) :
    φ.holds l (vectorOfFun f hf) ↔ ∀ᶠ t in l, (t, f t) ∈ φ.family :=
  (mem_genericFiber_family_iff φ (vectorOfFun f hf)).symm.trans (vectorOfFun_mem_genericFiber_iff hf)

end FiberFormula

end LeanOMIN
