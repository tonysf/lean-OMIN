import LeanOMIN.Chapter5.DefinableTypes
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.Order

/-!
# The Stone topology on definable types

Coste, Proposition 5.4 and Exercise 5.5. The type space is a closed subspace
of a product of discrete Boolean spaces. Its basic clopen sets record
membership of one definable set.
-/

open Set Filter Topology TopologicalSpace

namespace LeanOMIN.DefinableType

variable {S : OMinStructure} {n : ℕ}

theorem isClosed_typePoints (S : OMinStructure) (n : ℕ) :
    IsClosed {a : DefinableSet S n → Bool | IsDefinableTypePoint a} := by
  have hNot : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
  have hAnd : Continuous (fun b : Bool × Bool => b.1 && b.2) := continuous_of_discreteTopology
  have hAndEval (A B : DefinableSet S n) : Continuous (fun x : DefinableSet S n → Bool => x A && x B) := by
    have hPair : Continuous (fun x : DefinableSet S n → Bool => (x A, x B)) :=
      (continuous_apply A).prodMk (continuous_apply B)
    exact hAnd.comp hPair
  simp only [IsDefinableTypePoint, setOf_and, setOf_forall]
  exact (isClosed_eq (continuous_apply ⊤) continuous_const).inter
    ((isClosed_iInter fun A => isClosed_eq (continuous_apply Aᶜ) (hNot.comp (continuous_apply A))).inter
      (isClosed_iInter fun A => isClosed_iInter fun B =>
        isClosed_eq (continuous_apply (A ⊓ B)) (hAndEval A B)))

/-- The Stone space of definable types is compact. Its Hausdorff topology
is inherited from the Boolean product. -/
instance (S : OMinStructure) (n : ℕ) : CompactSpace (DefinableType S n) :=
  isCompact_iff_compactSpace.mp (isClosed_typePoints S n).isCompact

/-- The basic clopen set of types containing a definable set. -/
def basicClopen (A : DefinableSet S n) : Set (DefinableType S n) :=
  {p | p.val A = true}

theorem mem_basicClopen_iff (p : DefinableType S n) (A : DefinableSet S n) :
    p ∈ basicClopen A ↔ p.large A.val :=
  (p.large_iff_val A.property).symm

theorem isClopen_basicClopen (A : DefinableSet S n) : IsClopen (basicClopen A) := by
  have h : IsClopen ({true} : Set Bool) := ⟨isClosed_singleton, isOpen_discrete _⟩
  exact h.preimage ((continuous_apply A).comp continuous_subtype_val)

@[simp] theorem basicClopen_top : basicClopen (⊤ : DefinableSet S n) = univ := by
  ext p
  simp only [basicClopen, mem_setOf_eq, val_top, mem_univ]

@[simp] theorem basicClopen_bot : basicClopen (⊥ : DefinableSet S n) = ∅ := by
  ext p
  simp only [basicClopen, mem_setOf_eq, val_bot, Bool.false_eq_true, mem_empty_iff_false]

@[simp] theorem basicClopen_inf (A B : DefinableSet S n) :
    basicClopen (A ⊓ B) = basicClopen A ∩ basicClopen B := by
  ext p
  simp only [basicClopen, mem_setOf_eq, val_inf, Bool.and_eq_true, mem_inter_iff]

@[simp] theorem basicClopen_sup (A B : DefinableSet S n) :
    basicClopen (A ⊔ B) = basicClopen A ∪ basicClopen B := by
  ext p
  simp only [basicClopen, mem_setOf_eq, val_sup, Bool.or_eq_true, mem_union]

@[simp] theorem basicClopen_compl (A : DefinableSet S n) :
    basicClopen Aᶜ = (basicClopen A)ᶜ := by
  ext p
  simp only [basicClopen, mem_setOf_eq, val_compl, mem_compl_iff]
  cases p.val A <;> decide

theorem basicClopen_finset_inf {ι : Type*} (I : Finset ι) (A : ι → DefinableSet S n) :
    basicClopen (I.inf A) = ⋂ i ∈ I, basicClopen (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      rw [Finset.inf_insert, basicClopen_inf, ih]
      ext p
      simp

theorem basicClopen_finset_sup {ι : Type*} (I : Finset ι) (A : ι → DefinableSet S n) :
    basicClopen (I.sup A) = ⋃ i ∈ I, basicClopen (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      rw [Finset.sup_insert, basicClopen_sup, ih]
      ext p
      simp

/-- Coste, Proposition 5.4. The membership clopens form a basis for the
induced topology. -/
theorem isTopologicalBasis_basicClopen (S : OMinStructure) (n : ℕ) :
    IsTopologicalBasis (range (basicClopen : DefinableSet S n → Set (DefinableType S n))) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨A, rfl⟩
    exact (isClopen_basicClopen A).isOpen
  · intro p U hp hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨I, sets, hSets, hRect⟩ := isOpen_pi_iff.mp hV p.val hp
    let chooseSet (A : DefinableSet S n) := if p.val A = true then A else Aᶜ
    have hChoose (q : DefinableType S n) (A : DefinableSet S n) :
        q ∈ basicClopen (chooseSet A) ↔ q.val A = p.val A := by
      cases hpA : p.val A <;> cases hqA : q.val A <;>
        simp [chooseSet, hpA, hqA, basicClopen, q.val_compl]
    refine ⟨basicClopen (I.inf chooseSet), mem_range_self _, ?_, ?_⟩
    · rw [basicClopen_finset_inf]
      exact mem_iInter₂.mpr fun A _ => (hChoose p A).mpr rfl
    · intro q hq
      rw [basicClopen_finset_inf] at hq
      apply hRect
      intro A hA
      have hEq := (hChoose q A).mp (mem_iInter₂.mp hq A hA)
      rw [hEq]
      exact (hSets A hA).2

/-- The principal types are dense in the Stone space. -/
theorem dense_principal (S : OMinStructure) (n : ℕ) :
    Dense (range (principal S : Rn n → DefinableType S n)) := by
  rw [dense_iff_inter_open]
  intro U hU hNonempty
  obtain ⟨p, hp⟩ := hNonempty
  obtain ⟨_, ⟨A, rfl⟩, hpA, hSub⟩ :=
    (isTopologicalBasis_basicClopen S n).exists_subset_of_mem_open hp hU
  obtain ⟨x, hx⟩ := p.large_nonempty ((mem_basicClopen_iff p A).mp hpA)
  have hType : principal S x ∈ basicClopen A :=
    (mem_basicClopen_iff _ _).mpr ((principal_large_iff x A.property).mpr hx)
  exact ⟨principal S x, hSub hType, mem_range_self _⟩

theorem basicClopen_injective (S : OMinStructure) (n : ℕ) :
    Function.Injective (basicClopen : DefinableSet S n → Set (DefinableType S n)) := by
  intro A B he
  apply Subtype.ext
  ext x
  rw [← principal_large_iff x A.property, ← principal_large_iff x B.property,
    ← mem_basicClopen_iff, ← mem_basicClopen_iff, he]

/-- Coste, Exercise 5.5. Every clopen is represented by a unique definable set. -/
theorem existsUnique_basicClopen (S : OMinStructure) (n : ℕ) {U : Set (DefinableType S n)}
    (hU : IsClopen U) : ∃! A : DefinableSet S n, basicClopen A = U := by
  obtain ⟨I, hI, hEq⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open basicClopen
    (isTopologicalBasis_basicClopen S n) U hU.isClosed.isCompact hU.isOpen
  refine ⟨hI.toFinset.sup id, ?_, ?_⟩
  · change basicClopen (hI.toFinset.sup id) = U
    rw [basicClopen_finset_sup, hEq]
    simp
  · intro A hA
    apply basicClopen_injective S n
    rw [hA, basicClopen_finset_sup, hEq]
    simp

end LeanOMIN.DefinableType
