import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.Topology

open Set

namespace LeanOMIN.OMinStructure

/-- Quantifying over a positive real in the last coordinate preserves definability. -/
theorem definable_existsPositive (S : OMinStructure) {α : Type} [RnEncoding α]
    {P : α → ℝ → Prop} (h : DefinableSetOf S.Definable {p : α × ℝ | P p.1 p.2}) :
    DefinableSetOf S.Definable {x | ∃ r > 0, P x r} := by
  have hpos : DefinableSetOf S.Definable {p : α × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb (RnEncoding.dim α)) (S.definableIoi 0)
  exact definable_existsLast S (S.definable_inter hpos h)

/-- The points of a definable domain at which a definable scalar map is continuous
relative to that domain form a definable set. -/
theorem definableContinuousWithinAtLocus (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m)} {f : Rn m → ℝ} (hf : S.DefinableMap A f) :
    S.Definable {x ∈ A | ContinuousWithinAt f A x} := by
  classical
  have hA : S.Definable A := by
    have h := S.definable_preimageOn hf (B := Set.univ) (S.definable_univ (n := 1))
    change S.Definable {x : Rn m | x ∈ A ∧ f x ∈ (Set.univ : Set ℝ)} at h
    simpa only [Set.mem_univ, and_true] using h
  let T := ((Rn m × ℝ) × ℝ) × Rn m
  let x (p : T) := p.1.1.1
  let ε (p : T) := p.1.1.2
  let δ (p : T) := p.1.2
  let y (p : T) := p.2
  have hx : S.DefinableMap (Set.univ : Set T) x :=
    S.definableMap_coordinateEmbedding
      (((Fin.castAddEmb 1).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb m)) S.definable_univ
  have hy : S.DefinableMap (Set.univ : Set T) y :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (m + 1 + 1)) S.definable_univ
  have hd : S.DefinableMap (Set.univ : Set T) δ :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.last (m + 1)))
  have he : S.DefinableMap (Set.univ : Set T) ε :=
    S.definableCoordinateEval (Fin.castAdd m (Fin.castAdd 1 (Fin.last m)))
  have hnear := S.definable_preimageOn (S.definableMap_prodMk (S.definableMap_prodMk hx hd) hy)
    (B := {p : (Rn m × ℝ) × Rn m | dist p.2 p.1.1 < p.1.2}) (S.definableVariableBallRelation m)
  let U := {p : T | x p ∈ A ∧ y p ∈ A ∧ dist (y p) (x p) < δ p}
  have hU : DefinableSetOf S.Definable U := by
    have hu := S.definable_inter (S.definable_preimageOn hx (B := A) hA)
      (S.definable_inter (S.definable_preimageOn hy (B := A) hA) hnear)
    simpa only [U, Set.mem_univ, true_and] using hu
  have hx' : S.DefinableMap U x := S.definable_restrict (Set.subset_univ _) hU hx
  have hy' : S.DefinableMap U y := S.definable_restrict (Set.subset_univ _) hU hy
  have hfx : S.DefinableMap U (f ∘ x) := S.definable_comp hx' hf (fun _ hp => hp.1)
  have hfy : S.DefinableMap U (f ∘ y) := S.definable_comp hy' hf (fun _ hp => hp.2.1)
  have hdiff := definableMap_sub hfy hfx
  have hout : S.DefinableMap U (fun p => |f (y p) - f (x p)|) :=
    S.definable_comp hdiff S.definableAbs (fun _ _ => Set.mem_univ _)
  have he' : S.DefinableMap U ε := S.definable_restrict (Set.subset_univ _) hU he
  have hbad : DefinableSetOf S.Definable
      {p : T | p ∈ U ∧ ¬ |f (y p) - f (x p)| < ε p} :=
    S.definable_preimageOn (S.definableMap_prodMk hout he') (B := {p : ℝ × ℝ | ¬ p.1 < p.2})
      (S.definable_compl S.definable_lt)
  let bad (a : Rn m) (e d : ℝ) := ∃ b : Rn m,
    (a ∈ A ∧ b ∈ A ∧ dist b a < d) ∧ ¬ |f b - f a| < e
  have hbadPoint : DefinableSetOf S.Definable {p : (Rn m × ℝ) × ℝ | bad p.1.1 p.1.2 p.2} :=
    definable_existsLast S hbad
  have hgoodRadius : DefinableSetOf S.Definable
      {p : Rn m × ℝ | ∃ d > 0, ¬ bad p.1 p.2 d} :=
    definable_existsPositive S (S.definable_compl hbadPoint)
  have hfail : S.Definable {a : Rn m | ∃ e > 0, ¬ ∃ d > 0, ¬ bad a e d} :=
    definable_existsPositive S (P := fun a e => ¬ ∃ d > 0, ¬ bad a e d)
      (S.definable_compl hgoodRadius)
  convert S.definable_inter hA (S.definable_compl hfail) using 1
  ext a
  change (a ∈ A ∧ ContinuousWithinAt f A a) ↔ a ∈ A ∧ ¬ ∃ e > 0, ¬ ∃ d > 0, ¬ bad a e d
  apply and_congr_right
  intro ha
  rw [Metric.continuousWithinAt_iff]
  constructor
  · rintro h ⟨e, hepos, hnone⟩
    obtain ⟨d, hdpos, hd⟩ := h e hepos
    apply hnone
    refine ⟨d, hdpos, ?_⟩
    rintro ⟨b, ⟨_, hb, hdist⟩, hfar⟩
    exact hfar (by simpa only [Real.dist_eq] using hd hb hdist)
  · intro h e hepos
    have hex : ∃ d > 0, ¬ bad a e d := by
      by_contra hn
      exact h ⟨e, hepos, hn⟩
    obtain ⟨d, hdpos, hgood⟩ := hex
    refine ⟨d, hdpos, ?_⟩
    intro b hb hdist
    rw [Real.dist_eq]
    by_contra hfar
    exact hgood ⟨b, ⟨ha, hb, hdist⟩, hfar⟩

end LeanOMIN.OMinStructure
