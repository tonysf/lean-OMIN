import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Matrix.Mul

open Set Function
open scoped BigOperators

namespace LeanOMIN.OMinStructure

variable {S : OMinStructure}

/-- A finite sum of definable scalar maps is definable on their common domain. -/
theorem definableMap_finset_sum {α : Type} {ι : Type*} [RnEncoding α]
    {A : Set α} (hA : DefinableSetOf S.Definable A) (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, S.DefinableMap A (f i)) : S.DefinableMap A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using S.definable_const A (0 : ℝ) hA
  | insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self i s)
      have hrest := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using definableMap_add hfi hrest

/-- The Euclidean coordinate pairing of two definable vector-valued maps is definable. -/
theorem definableMap_dotProduct {α : Type} [RnEncoding α] {n : ℕ}
    {A : Set α} (hA : DefinableSetOf S.Definable A) {f g : α → Rn n}
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => dotProduct (f x) (g x)) := by
  unfold dotProduct
  exact definableMap_finset_sum hA Finset.univ fun i _ =>
    definableMap_mul (S.definableMap_coordinate hf i) (S.definableMap_coordinate hg i)

theorem definableDotProduct (S : OMinStructure) (n : ℕ) :
    S.DefinableMap (univ : Set (Rn n × Rn n)) (fun p => dotProduct p.1 p.2) := by
  have hfst : S.DefinableMap (univ : Set (Rn n × Rn n)) Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ
  have hsnd : S.DefinableMap (univ : Set (Rn n × Rn n)) Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ
  exact definableMap_dotProduct (A := (univ : Set (Rn n × Rn n))) S.definable_univ hfst hsnd

/-- The distance induced by the product norm on `Rn n` is definable. -/
theorem definableDistance (S : OMinStructure) (n : ℕ) :
    S.DefinableMap (univ : Set (Rn n × Rn n)) (fun p => dist p.1 p.2) := by
  let P := ((Rn n × Rn n) × ℝ) × ℝ
  let Bad (p : P) : Prop :=
    (dist p.1.1.1 p.1.1.2 < p.2 ∧ ¬ p.1.2 < p.2) ∨
      (p.1.2 < p.2 ∧ ¬ dist p.1.1.1 p.1.1.2 < p.2)
  let x : Fin n ↪ Fin ((n + n + 1) + 1) :=
    ((Fin.castAddEmb n).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb 1)
  let y : Fin n ↪ Fin ((n + n + 1) + 1) :=
    ((Fin.natAddEmb n).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb 1)
  have hx : S.DefinableMap (univ : Set P) (fun p => p.1.1.1) :=
    S.definableMap_coordinateEmbedding x S.definable_univ
  have hy : S.DefinableMap (univ : Set P) (fun p => p.1.1.2) :=
    S.definableMap_coordinateEmbedding y S.definable_univ
  have hr : S.DefinableMap (univ : Set P) (fun p => p.2) :=
    S.definableCoordinateEval (Fin.last (n + n + 1))
  have hDist : DefinableSetOf S.Definable {p : P | dist p.1.1.1 p.1.1.2 < p.2} := by
    simpa only [mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hy hr) hx)
        (B := {q : (Rn n × ℝ) × Rn n | dist q.2 q.1.1 < q.1.2})
        (S.definableVariableBallRelation n)
  have hCut : DefinableSetOf S.Definable {p : P | p.1.2 < p.2} :=
    S.definable_lt_coordinates (Fin.castAdd 1 (Fin.last (n + n))) (Fin.last (n + n + 1))
  have hBad : DefinableSetOf S.Definable {p : P | Bad p} :=
    S.definable_union (S.definable_inter hDist (S.definable_compl hCut))
      (S.definable_inter hCut (S.definable_compl hDist))
  have hExists : DefinableSetOf S.Definable {p : (Rn n × Rn n) × ℝ | ∃ r : ℝ, Bad (p, r)} :=
    S.definable_existsLast (P := fun p r => Bad (p, r)) hBad
  have hNoBad : DefinableSetOf S.Definable {p : (Rn n × Rn n) × ℝ | ¬ ∃ r : ℝ, Bad (p, r)} :=
    S.definable_compl hExists
  have hGraph : rawGraph (univ : Set (Rn n × Rn n)) (fun p => dist p.1 p.2) =
      {p : (Rn n × Rn n) × ℝ | ¬ ∃ r : ℝ, Bad (p, r)} := by
    ext p
    simp only [rawGraph, mem_setOf_eq, mem_univ, true_and, Bad]
    constructor
    · intro he
      rw [he]
      simp
    · intro h
      rcases lt_trichotomy p.2 (dist p.1.1 p.1.2) with hlt | he | hgt
      · exact (h ⟨dist p.1.1 p.1.2, Or.inr ⟨hlt, lt_irrefl _⟩⟩).elim
      · exact he
      · exact (h ⟨p.2, Or.inl ⟨hgt, lt_irrefl _⟩⟩).elim
  change DefinableSetOf S.Definable (rawGraph (univ : Set (Rn n × Rn n)) (fun p => dist p.1 p.2))
  rw [hGraph]
  exact hNoBad

theorem definableNorm (S : OMinStructure) (n : ℕ) :
    S.DefinableMap (univ : Set (Rn n)) (fun x => ‖x‖) := by
  have hId : S.DefinableMap (univ : Set (Rn n)) (fun x => x) :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hZero : S.DefinableMap (univ : Set (Rn n)) (fun _ => (0 : Rn n)) :=
    S.definable_const _ 0 S.definable_univ
  simpa only [comp_def, dist_zero_right] using
    S.definable_comp (S.definableMap_prodMk hId hZero) (S.definableDistance n) (mapsTo_univ _ _)

theorem definableMap_dist {α : Type} [RnEncoding α] {n : ℕ} {A : Set α} {f g : α → Rn n}
    (hf : S.DefinableMap A f) (hg : S.DefinableMap A g) :
    S.DefinableMap A (fun x => dist (f x) (g x)) :=
  S.definable_comp (S.definableMap_prodMk hf hg) (S.definableDistance n) (mapsTo_univ _ _)

theorem definableMap_norm {α : Type} [RnEncoding α] {n : ℕ} {A : Set α} {f : α → Rn n}
    (hf : S.DefinableMap A f) : S.DefinableMap A (fun x => ‖f x‖) :=
  S.definable_comp hf (S.definableNorm n) (mapsTo_univ _ _)

end LeanOMIN.OMinStructure
