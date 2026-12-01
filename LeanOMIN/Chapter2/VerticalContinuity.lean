import LeanOMIN.Chapter2.CoordinateEval
import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Ominimal.RealField

open Set

namespace LeanOMIN.OMinStructure

private theorem definable_existsPositiveLast (S : OMinStructure) {X : Type} [RnEncoding X]
    {P : X → ℝ → Prop} (h : DefinableSetOf S.Definable {p : X × ℝ | P p.1 p.2}) :
    DefinableSetOf S.Definable {x | ∃ r > 0, P x r} := by
  have hpos : DefinableSetOf S.Definable {p : X × ℝ | 0 < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb (RnEncoding.dim X)) (S.definableIoi 0)
  exact S.definable_existsLast (S.definable_inter hpos h)

/-- Continuity of a scalar map in its last variable is a definable condition on its domain. -/
theorem definableVerticalContinuityLocus (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {A : Set (Rn m × ℝ)} {f : Rn m × ℝ → ℝ} (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {p ∈ A |
      ContinuousWithinAt (fun u => f (p.1, u)) {u | (p.1, u) ∈ A} p.2} := by
  classical
  have hA : DefinableSetOf S.Definable A := by
    have h := S.definable_preimageOn hf (B := Set.univ) (S.definable_univ (n := 1))
    simpa only [Set.mem_univ, and_true] using h
  let T := (((Rn m × ℝ) × ℝ) × ℝ) × ℝ
  let x (p : T) := p.1.1.1.1
  let t (p : T) := p.1.1.1.2
  let ε (p : T) := p.1.1.2
  let δ (p : T) := p.1.2
  let u (p : T) := p.2
  have hx : S.DefinableMap (Set.univ : Set T) x :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 4) S.definable_univ
  have ht : S.DefinableMap (Set.univ : Set T) t :=
    S.definableCoordinateEval (Fin.castAdd 3 (Fin.last m))
  have he : S.DefinableMap (Set.univ : Set T) ε :=
    S.definableCoordinateEval (Fin.castAdd 2 (Fin.last (m + 1)))
  have hd : S.DefinableMap (Set.univ : Set T) δ :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.last (m + 2)))
  have hu : S.DefinableMap (Set.univ : Set T) u :=
    S.definableCoordinateEval (Fin.last (m + 3))
  have hxt := S.definableMap_prodMk hx ht
  have hxu := S.definableMap_prodMk hx hu
  have hdistance : S.DefinableMap (Set.univ : Set T) (fun p => |u p - t p|) :=
    S.definable_comp (definableMap_sub hu ht) S.definableAbs (fun _ _ => Set.mem_univ _)
  let U := {p : T | (x p, t p) ∈ A ∧ (x p, u p) ∈ A ∧ |u p - t p| < δ p}
  have hU : DefinableSetOf S.Definable U := by
    have h := S.definable_inter (S.definable_preimageOn hxt (B := A) hA)
      (S.definable_inter (S.definable_preimageOn hxu (B := A) hA)
        (S.definable_lt_of_definableMaps hdistance hd))
    simpa only [U, Set.mem_univ, true_and] using h
  have hxt' := S.definable_restrict (Set.subset_univ U) hU hxt
  have hxu' := S.definable_restrict (Set.subset_univ U) hU hxu
  have hft : S.DefinableMap U (fun p => f (x p, t p)) :=
    S.definable_comp hxt' hf (fun _ hp => hp.1)
  have hfu : S.DefinableMap U (fun p => f (x p, u p)) :=
    S.definable_comp hxu' hf (fun _ hp => hp.2.1)
  have houtput : S.DefinableMap U (fun p => |f (x p, u p) - f (x p, t p)|) :=
    S.definable_comp (definableMap_sub hfu hft) S.definableAbs (fun _ _ => Set.mem_univ _)
  have he' : S.DefinableMap U ε := S.definable_restrict (Set.subset_univ _) hU he
  have hbad : DefinableSetOf S.Definable
      {p : T | p ∈ U ∧ ¬ |f (x p, u p) - f (x p, t p)| < ε p} :=
    S.definable_preimageOn (S.definableMap_prodMk houtput he') (B := {q : ℝ × ℝ | ¬ q.1 < q.2})
      (S.definable_compl S.definable_lt)
  let bad (p : Rn m × ℝ) (e d : ℝ) := ∃ v : ℝ,
    (p ∈ A ∧ (p.1, v) ∈ A ∧ |v - p.2| < d) ∧ ¬ |f (p.1, v) - f p| < e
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
  change (p ∈ A ∧ ContinuousWithinAt (fun v => f (p.1, v)) {v | (p.1, v) ∈ A} p.2) ↔
    p ∈ A ∧ ¬ ∃ e > 0, ¬ ∃ d > 0, ¬ bad p e d
  apply and_congr_right
  intro hp
  rw [Metric.continuousWithinAt_iff]
  constructor
  · rintro h ⟨e, hepos, hnone⟩
    obtain ⟨d, hdpos, hd⟩ := h e hepos
    apply hnone
    refine ⟨d, hdpos, ?_⟩
    rintro ⟨v, ⟨_, hv, hdist⟩, hfar⟩
    exact hfar (by simpa only [Real.dist_eq] using hd hv (by simpa only [Real.dist_eq] using hdist))
  · intro h e hepos
    have hex : ∃ d > 0, ¬ bad p e d := by
      by_contra hn
      exact h ⟨e, hepos, hn⟩
    obtain ⟨d, hdpos, hgood⟩ := hex
    refine ⟨d, hdpos, ?_⟩
    intro v hv hdist
    rw [Real.dist_eq]
    by_contra hfar
    exact hgood ⟨v, ⟨hp, hv, by simpa only [Real.dist_eq] using hdist⟩, hfar⟩

/-- On a product domain, the endpoints of continuous initial vertical intervals
form a definable family, with the right endpoint allowed to equal the domain bound. -/
theorem definableVerticalContinuousOnIoo (S : OMinStructure) [DefinableRealField S] {m : ℕ}
    {U : Set (Rn m)} {f : Rn m × ℝ → ℝ} {a b : ℝ} (hU : S.Definable U)
    (hf : S.DefinableMap (U ×ˢ Ioo a b) f) :
    DefinableSetOf S.Definable {p : Rn m × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioc a b ∧
      ContinuousOn (fun t => f (p.1, t)) (Ioo a p.2)} := by
  let C := {p ∈ U ×ˢ Ioo a b |
    ContinuousWithinAt (fun t => f (p.1, t)) {t | (p.1, t) ∈ U ×ˢ Ioo a b} p.2}
  have hC : DefinableSetOf S.Definable C := S.definableVerticalContinuityLocus hf
  have hIoc : DefinableSetOf S.Definable (Ioc a b) := by
    change S.Definable (encodeSet ℝ (Ioc a b))
    convert S.definable_inter (S.definableIoi a) (S.definable_compl (S.definableIoi b)) using 1
    ext z
    change (a < rn1ToScalar z ∧ rn1ToScalar z ≤ b) ↔
      a < rn1ToScalar z ∧ ¬ b < rn1ToScalar z
    rw [not_lt]
  have hDomain : DefinableSetOf S.Definable (U ×ˢ Ioc a b) := S.definable_prod hU hIoc
  let T := (Rn m × ℝ) × ℝ
  have hx : S.DefinableMap (univ : Set T) (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 2) S.definable_univ
  have ht : S.DefinableMap (univ : Set T) (fun p => p.2) :=
    S.definableCoordinateEval (Fin.last (m + 1))
  have hAt : DefinableSetOf S.Definable {p : T | (p.1.1, p.2) ∈ C} := by
    simpa only [Set.mem_univ, true_and] using
      S.definable_preimageOn (S.definableMap_prodMk hx ht) hC
  have hAbove : DefinableSetOf S.Definable {p : T | a < p.2} :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb (m + 1)) (S.definableIoi a)
  have hBelow : DefinableSetOf S.Definable {p : T | p.2 < p.1.2} :=
    S.definable_lt_coordinates (Fin.last (m + 1)) (Fin.castAdd 1 (Fin.last m))
  have hBad : DefinableSetOf S.Definable {p : Rn m × ℝ | ∃ t ∈ Ioo a p.2, (p.1, t) ∉ C} :=
    S.definable_existsLast (S.definable_inter (S.definable_inter hAbove hBelow)
      (S.definable_compl hAt))
  change S.Definable (encodeSet (Rn m × ℝ) _)
  convert S.definable_inter hDomain (S.definable_compl hBad) using 1
  ext z
  let p := (RnEncoding.equiv (α := Rn m × ℝ)).symm z
  change (p.1 ∈ U ∧ p.2 ∈ Ioc a b ∧ ContinuousOn (fun t => f (p.1, t)) (Ioo a p.2)) ↔
    (p.1 ∈ U ∧ p.2 ∈ Ioc a b) ∧ ¬ ∃ t ∈ Ioo a p.2, (p.1, t) ∉ C
  constructor
  · rintro ⟨hx, hr, hcont⟩
    refine ⟨⟨hx, hr⟩, ?_⟩
    rintro ⟨t, ht, hnot⟩
    apply hnot
    exact ⟨⟨hx, ht.1, ht.2.trans_le hr.2⟩,
      ((hcont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)).continuousWithinAt⟩
  · rintro ⟨⟨hx, hr⟩, hall⟩
    refine ⟨hx, hr, fun t ht => ?_⟩
    have hc : (p.1, t) ∈ C := by
      by_contra hn
      exact hall ⟨t, ht, hn⟩
    exact hc.2.mono fun u hu => ⟨hx, hu.1, hu.2.trans_le hr.2⟩

end LeanOMIN.OMinStructure
