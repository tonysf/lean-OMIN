import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.Topology

open Set

namespace LeanOMIN.OMinStructure

private theorem definable_existsPositiveLast (S : OMinStructure) {X : Type} [RnEncoding X]
    {P : X → ℝ → Prop} (h : DefinableSetOf S.Definable {p : X × ℝ | P p.1 p.2}) :
    DefinableSetOf S.Definable {x | ∃ r > 0, P x r} := by
  have hpos : DefinableSetOf S.Definable {p : X × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb (RnEncoding.dim X)) (S.definableIoi 0)
  exact S.definable_existsLast (S.definable_inter hpos h)

/-- Continuity of a definable scalar map in its base variables at fixed height
is a definable condition on its domain. -/
theorem definableHorizontalContinuityLocus (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m × ℝ)} {f : Rn m × ℝ → ℝ} (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {p ∈ A |
      ContinuousWithinAt (fun y => f (y, p.2)) {y | (y, p.2) ∈ A} p.1} := by
  classical
  have hA : DefinableSetOf S.Definable A := by
    have h := S.definable_preimageOn hf (B := Set.univ) (S.definable_univ (n := 1))
    simpa only [Set.mem_univ, and_true] using h
  let T := (((Rn m × ℝ) × ℝ) × ℝ) × Rn m
  let x (p : T) := p.1.1.1.1
  let t (p : T) := p.1.1.1.2
  let ε (p : T) := p.1.1.2
  let δ (p : T) := p.1.2
  let y (p : T) := p.2
  have hx : S.DefinableMap (Set.univ : Set T) x :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb 3).trans (Fin.castAddEmb m))
      S.definable_univ
  have hy : S.DefinableMap (Set.univ : Set T) y :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (m + 3)) S.definable_univ
  have ht : S.DefinableMap (Set.univ : Set T) t :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.castAdd 2 (Fin.last m)))
  have he : S.DefinableMap (Set.univ : Set T) ε :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.castAdd 1 (Fin.last (m + 1))))
  have hd : S.DefinableMap (Set.univ : Set T) δ :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.last (m + 2)))
  have hxt := S.definableMap_prodMk hx ht
  have hyt := S.definableMap_prodMk hy ht
  have hnear := S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hx hd) hy)
    (B := {q : (Rn m × ℝ) × Rn m | dist q.2 q.1.1 < q.1.2}) (S.definableVariableBallRelation m)
  let U := {p : T | (x p, t p) ∈ A ∧ (y p, t p) ∈ A ∧ dist (y p) (x p) < δ p}
  have hU : DefinableSetOf S.Definable U := by
    have hu := S.definable_inter (S.definable_preimageOn hxt (B := A) hA)
      (S.definable_inter (S.definable_preimageOn hyt (B := A) hA) hnear)
    simpa only [U, Set.mem_univ, true_and] using hu
  have hxt' := S.definable_restrict (Set.subset_univ U) hU hxt
  have hyt' := S.definable_restrict (Set.subset_univ U) hU hyt
  have hfx : S.DefinableMap U (fun p => f (x p, t p)) :=
    S.definable_comp hxt' hf (fun _ hp => hp.1)
  have hfy : S.DefinableMap U (fun p => f (y p, t p)) :=
    S.definable_comp hyt' hf (fun _ hp => hp.2.1)
  have hdiff := definableMap_sub hfy hfx
  have hout : S.DefinableMap U (fun p => |f (y p, t p) - f (x p, t p)|) :=
    S.definable_comp hdiff S.definableAbs (fun _ _ => Set.mem_univ _)
  have he' : S.DefinableMap U ε := S.definable_restrict (Set.subset_univ _) hU he
  have hbad : DefinableSetOf S.Definable
      {p : T | p ∈ U ∧ ¬ |f (y p, t p) - f (x p, t p)| < ε p} :=
    S.definable_preimageOn (S.definableMap_prodMk hout he') (B := {q : ℝ × ℝ | ¬ q.1 < q.2})
      (S.definable_compl S.definable_lt)
  let bad (p : Rn m × ℝ) (e d : ℝ) := ∃ y : Rn m,
    (p ∈ A ∧ (y, p.2) ∈ A ∧ dist y p.1 < d) ∧ ¬ |f (y, p.2) - f p| < e
  have hbadPoint : DefinableSetOf S.Definable {p : ((Rn m × ℝ) × ℝ) × ℝ |
      bad p.1.1 p.1.2 p.2} := S.definable_existsLast hbad
  have hgoodRadius : DefinableSetOf S.Definable
      {p : (Rn m × ℝ) × ℝ | ∃ d > 0, ¬ bad p.1 p.2 d} :=
    definable_existsPositiveLast S (S.definable_compl hbadPoint)
  have hfail : DefinableSetOf S.Definable {p : Rn m × ℝ |
      ∃ e > 0, ¬ ∃ d > 0, ¬ bad p e d} :=
    definable_existsPositiveLast S (P := fun p e => ¬ ∃ d > 0, ¬ bad p e d)
      (S.definable_compl hgoodRadius)
  change S.Definable (encodeSet (Rn m × ℝ) _)
  convert S.definable_inter hA (S.definable_compl hfail) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
  change (p ∈ A ∧ ContinuousWithinAt (fun y => f (y, p.2)) {y | (y, p.2) ∈ A} p.1) ↔
    p ∈ A ∧ ¬ ∃ e > 0, ¬ ∃ d > 0, ¬ bad p e d
  apply and_congr_right
  intro hp
  rw [Metric.continuousWithinAt_iff]
  constructor
  · rintro h ⟨e, hepos, hnone⟩
    obtain ⟨d, hdpos, hd⟩ := h e hepos
    apply hnone
    refine ⟨d, hdpos, ?_⟩
    rintro ⟨b, ⟨_, hb, hdist⟩, hfar⟩
    exact hfar (by simpa only [Real.dist_eq] using hd hb hdist)
  · intro h e hepos
    have hex : ∃ d > 0, ¬ bad p e d := by
      by_contra hn
      exact h ⟨e, hepos, hn⟩
    obtain ⟨d, hdpos, hgood⟩ := hex
    refine ⟨d, hdpos, ?_⟩
    intro b hb hdist
    rw [Real.dist_eq]
    by_contra hfar
    exact hgood ⟨b, ⟨hp, hb, hdist⟩, hfar⟩

end LeanOMIN.OMinStructure
