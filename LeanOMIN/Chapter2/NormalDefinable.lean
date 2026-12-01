import LeanOMIN.Chapter2.FiberFrontier
import LeanOMIN.Chapter2.NormalSlab
import LeanOMIN.Ominimal.Topology

open Set

namespace LeanOMIN.OMinStructure

private abbrev SlabParameters (m : ℕ) := (((Rn m × ℝ) × ℝ) × ℝ) × ℝ

private theorem definableNormalSlab (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) :
    DefinableSetOf S.Definable {p : SlabParameters m |
      normalSlab A p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2} := by
  let P := SlabParameters m
  let x (p : P) := p.1.1.1.1
  let t (p : P) := p.1.1.1.2
  let d (p : P) := p.1.1.2
  let s (p : P) := p.1.2
  let r (p : P) := p.2
  let V := P × Rn m
  let W := V × ℝ
  have hx : S.DefinableMap (Set.univ : Set V) (fun v => x v.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb 4).trans (Fin.castAddEmb m))
      S.definable_univ
  have hy : S.DefinableMap (Set.univ : Set V) (fun v => v.2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (m + 4)) S.definable_univ
  have hd : S.DefinableMap (Set.univ : Set V) (fun v => d v.1) :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.castAdd 2 (Fin.last (m + 1))))
  have hbase : DefinableSetOf S.Definable {v : V | v.2 ∈ Metric.ball (x v.1) (d v.1)} := by
    have h := S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hx hd) hy)
      (B := {q : (Rn m × ℝ) × Rn m | dist q.2 q.1.1 < q.1.2})
      (S.definableVariableBallRelation m)
    simpa only [Metric.mem_ball, Set.mem_univ, true_and] using h
  have ht : S.DefinableMap (Set.univ : Set W) (fun w => t w.1.1) :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 3 (Fin.last m))))
  have hr : S.DefinableMap (Set.univ : Set W) (fun w => r w.1.1) :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.castAdd m (Fin.last (m + 3))))
  have hs : S.DefinableMap (Set.univ : Set W) (fun w => s w.1.1) :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.last (m + 2)))))
  have hu : S.DefinableMap (Set.univ : Set W) (fun w => w.2) :=
    S.definableCoordinateEval (Fin.last (m + 4 + m))
  have hdist : S.DefinableMap (Set.univ : Set W) (fun w => dist w.2 (t w.1.1)) := by
    rw [show (fun w : W => dist w.2 (t w.1.1)) = fun w => |w.2 - t w.1.1| by
      funext w; exact Real.dist_eq _ _]
    exact S.definable_comp (definableMap_sub hu ht) S.definableAbs (fun _ _ => Set.mem_univ _)
  have hvert : DefinableSetOf S.Definable {w : W | w.2 ∈ Metric.ball (t w.1.1) (r w.1.1)} := by
    simpa only [Metric.mem_ball, Set.mem_univ, true_and] using S.definable_lt_of_definableMaps hdist hr
  have hout : DefinableSetOf S.Definable {w : W | w.2 ∉ Metric.closedBall (t w.1.1) (s w.1.1)} := by
    simpa only [Metric.mem_closedBall, not_le, Set.mem_univ, true_and] using
      S.definable_lt_of_definableMaps hs hdist
  have hy' : S.DefinableMap (Set.univ : Set W) (fun w => w.1.2) :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb (m + 4)).trans (Fin.castAddEmb 1))
      S.definable_univ
  have hfamily {B : Set (Rn (m + 1))} (hB : S.Definable B) :
      DefinableSetOf S.Definable {w : W | w.2 ∈ realFiber B w.1.2} := by
    simpa only [Set.mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hy' hu) (definable_realFiberRelation hB)
  have hone : DefinableSetOf S.Definable {v : V |
      ∃! u, u ∈ Metric.ball (t v.1) (r v.1) ∧ u ∈ realFiber A v.2} :=
    S.definable_existsUniqueReal (S.definable_inter hvert (hfamily hA))
  have hmiss : DefinableSetOf S.Definable {p : P | ∃ y ∈ Metric.ball (x p) (d p),
      ¬ ∃! u, u ∈ Metric.ball (t p) (r p) ∧ u ∈ realFiber A y} :=
    S.definable_existsLast (S.definable_inter hbase (S.definable_compl hone))
  have hbadBoundsAt : DefinableSetOf S.Definable {v : V |
      ∃ u ∈ Metric.ball (t v.1) (r v.1), u ∈ realFiber A v.2 ∧ u ∉ Metric.closedBall (t v.1) (s v.1)} :=
    S.definable_existsLast (S.definable_inter hvert (S.definable_inter (hfamily hA) hout))
  have hbadBounds : DefinableSetOf S.Definable {p : P | ∃ y ∈ Metric.ball (x p) (d p),
      ∃ u ∈ Metric.ball (t p) (r p), u ∈ realFiber A y ∧ u ∉ Metric.closedBall (t p) (s p)} :=
    S.definable_existsLast (S.definable_inter hbase hbadBoundsAt)
  have hbadClosureAt : DefinableSetOf S.Definable {v : V |
      ∃ u ∈ Metric.ball (t v.1) (r v.1), u ∈ realFiber (closure A) v.2 ∧ u ∉ realFiber A v.2} :=
    S.definable_existsLast (S.definable_inter hvert
      (S.definable_inter (hfamily (S.definableClosure hA)) (S.definable_compl (hfamily hA))))
  have hbadClosure : DefinableSetOf S.Definable {p : P | ∃ y ∈ Metric.ball (x p) (d p),
      ∃ u ∈ Metric.ball (t p) (r p), u ∈ realFiber (closure A) y ∧ u ∉ realFiber A y} :=
    S.definable_existsLast (S.definable_inter hbase hbadClosureAt)
  have positive (i : Fin (m + 4)) : S.Definable {z : Rn (m + 4) | 0 < z i} :=
    S.definable_preimage_coordinateEmbedding ⟨fun _ => i, fun a b _ =>
      (Fin.eq_zero a).trans (Fin.eq_zero b).symm⟩ (S.definableIoi 0)
  have hradii : DefinableSetOf S.Definable {p : P | 0 < d p ∧ 0 < s p ∧ s p < r p} :=
    S.definable_inter (positive (Fin.castAdd 2 (Fin.last (m + 1))))
      (S.definable_inter (positive (Fin.castAdd 1 (Fin.last (m + 2))))
        (S.definable_lt_coordinates (Fin.castAdd 1 (Fin.last (m + 2))) (Fin.last (m + 3))))
  change S.Definable (encodeSet P _)
  convert S.definable_inter hradii (S.definable_inter (S.definable_compl hmiss)
    (S.definable_inter (S.definable_compl hbadBounds) (S.definable_compl hbadClosure))) using 1
  ext z
  let p := (RnEncoding.equiv (α := P)).symm z
  change normalSlab A (x p) (t p) (d p) (s p) (r p) ↔ _
  simp only [normalSlab, mem_inter_iff, mem_compl_iff, encodeSet, mem_preimage, mem_setOf_eq,
    not_exists, not_and, not_not, realFiber]
  tauto

theorem definableNormalFiberPoints (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | normalFiberPoint A p.1 p.2} := by
  have hslab : DefinableSetOf S.Definable
      {p : Rn m × ℝ | ∃ d s r : ℝ, normalSlab A p.1 p.2 d s r} :=
    S.definable_existsLast (S.definable_existsLast (S.definable_existsLast (S.definableNormalSlab hA)))
  change S.Definable (encodeSet (Rn m × ℝ) _)
  convert S.definable_union (S.definable_compl (definable_realFiberRelation (S.definableClosure hA)))
    (S.definable_inter (definable_realFiberRelation hA) hslab) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
  change normalFiberPoint A p.1 p.2 ↔
    Fin.append p.1 (scalarToRn1 p.2) ∉ closure A ∨
      (Fin.append p.1 (scalarToRn1 p.2) ∈ A ∧ ∃ d s r : ℝ, normalSlab A p.1 p.2 d s r)
  exact normalFiberPoint_iff

/-- In the bounded finite-fiber case of Coste's induction, the good locus is definable. -/
theorem definableGoodFiberLocus (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn (m + 1))} (hA : S.Definable A)
    (hfin : ∀ y : Rn m, Finite {t : ℝ // Fin.append y (scalarToRn1 t) ∈ A})
    (hbounded : ∀ ⦃y : Rn m⦄ ⦃t : ℝ⦄, Fin.append y (scalarToRn1 t) ∈ A → t ∈ Icc (-1 : ℝ) 1) :
    S.Definable (goodFiberLocus A) := by
  have hrange : DefinableSetOf S.Definable {p : Rn m × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb m) (S.definableIcc (-1) 1)
  have hbadPair : DefinableSetOf S.Definable {p : Rn m × ℝ |
      p.2 ∈ Icc (-1 : ℝ) 1 ∧ ¬ normalFiberPoint A p.1 p.2} :=
    S.definable_inter hrange (S.definable_compl (S.definableNormalFiberPoints hA))
  have hbad : S.Definable {x : Rn m | ∃ t ∈ Icc (-1 : ℝ) 1, ¬ normalFiberPoint A x t} :=
    S.definable_existsLast (P := fun (x : Rn m) (t : ℝ) =>
      t ∈ Icc (-1 : ℝ) 1 ∧ ¬ normalFiberPoint A x t) hbadPair
  convert S.definable_compl hbad using 1
  ext x
  change x ∈ goodFiberLocus A ↔ ¬ ∃ t ∈ Icc (-1 : ℝ) 1, ¬ normalFiberPoint A x t
  constructor
  · intro hx h
    obtain ⟨t, -, hn⟩ := h
    exact hn (normalFiberPoint_of_good hfin hx t)
  · intro hx
    apply mem_goodFiberLocus_of_normal hfin isCompact_Icc hbounded
    intro t ht
    by_contra hn
    exact hx ⟨t, ht, hn⟩

end LeanOMIN.OMinStructure
