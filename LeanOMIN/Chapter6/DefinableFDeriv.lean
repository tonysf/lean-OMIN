import LeanOMIN.Chapter6.CoordinateGradient
import LeanOMIN.Chapter2.ContinuityLocus
import LeanOMIN.Ominimal.LinearAlgebra

open Set Filter Topology

namespace LeanOMIN.OMinStructure

/-- The relation expressing that a scalar function has a given differential
relative to its definable domain is definable in coordinate form. -/
theorem definableHasFDerivWithinAt (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable
      {p : Rn n × Rn n | p.1 ∈ A ∧ HasFDerivWithinAt f (coordinateLinearMap p.2) A p.1} := by
  let P := Rn n × Rn n
  let T := ((P × ℝ) × ℝ) × Rn n
  let x (p : T) := p.1.1.1.1
  let a (p : T) := p.1.1.1.2
  let ε (p : T) := p.1.1.2
  let δ (p : T) := p.1.2
  let y (p : T) := p.2
  let firstBlock : Fin (n + n) ↪ Fin (((n + n + 1) + 1) + n) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb n)
  have hx : S.DefinableMap (univ : Set T) x :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb n).trans firstBlock) S.definable_univ
  have ha : S.DefinableMap (univ : Set T) a :=
    S.definableMap_coordinateEmbedding ((Fin.natAddEmb n).trans firstBlock) S.definable_univ
  have hε : S.DefinableMap (univ : Set T) ε :=
    S.definableCoordinateEval (Fin.castAdd n (Fin.castAdd 1 (Fin.last (n + n))))
  have hδ : S.DefinableMap (univ : Set T) δ :=
    S.definableCoordinateEval (Fin.castAdd n (Fin.last (n + n + 1)))
  have hy : S.DefinableMap (univ : Set T) y :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + n + 1 + 1)) S.definable_univ
  have hd := definableMap_dist hy hx
  let U := {p : T | x p ∈ A ∧ y p ∈ A ∧ dist (y p) (x p) < δ p}
  have hU : DefinableSetOf S.Definable U := by
    simpa only [U, mem_univ, true_and] using
      S.definable_inter (S.definable_preimageOn hx hA)
        (S.definable_inter (S.definable_preimageOn hy hA) (S.definable_lt_of_definableMaps hd hδ))
  have hxU := S.definable_restrict (subset_univ U) hU hx
  have hyU := S.definable_restrict (subset_univ U) hU hy
  have haU := S.definable_restrict (subset_univ U) hU ha
  have hfx := S.definable_comp hxU hf (fun _ hp => hp.1)
  have hfy := S.definable_comp hyU hf (fun _ hp => hp.2.1)
  have hLinear := definableMap_sub (definableMap_dotProduct hU haU hyU) (definableMap_dotProduct hU haU hxU)
  have hError := S.definable_comp (definableMap_sub (definableMap_sub hfy hfx) hLinear)
    S.definableAbs (mapsTo_univ _ _)
  have hBound := definableMap_mul (S.definable_restrict (subset_univ U) hU hε)
    (S.definable_restrict (subset_univ U) hU hd)
  let badPoint (p : (P × ℝ) × ℝ) (z : Rn n) :=
    p.1.1.1 ∈ A ∧ z ∈ A ∧ dist z p.1.1.1 < p.2 ∧ p.1.2 * dist z p.1.1.1 <
      |f z - f p.1.1.1 - (dotProduct p.1.1.2 z - dotProduct p.1.1.2 p.1.1.1)|
  let bad (p : P) (e d : ℝ) :=
    ∃ z ∈ A, dist z p.1 < d ∧ e * dist z p.1 <
      |f z - f p.1 - (dotProduct p.2 z - dotProduct p.2 p.1)|
  have hBadPoint : DefinableSetOf S.Definable
      {p : (P × ℝ) × ℝ | p.1.1.1 ∈ A ∧ bad p.1.1 p.1.2 p.2} := by
    have hBad : DefinableSetOf S.Definable {p : T | badPoint p.1 p.2} := by
      simpa only [badPoint, U, x, a, ε, δ, y, Function.comp_apply, mem_setOf_eq, and_assoc] using
        S.definable_lt_of_definableMaps hBound hError
    simpa only [bad, badPoint, exists_and_left] using S.definable_existsLast (P := badPoint) hBad
  let good (p : P) (e : ℝ) := ∃ d > 0, ¬ (p.1 ∈ A ∧ bad p e d)
  have hGoodRadius : DefinableSetOf S.Definable {p : P × ℝ | good p.1 p.2} :=
    S.definable_existsPositive (S.definable_compl hBadPoint)
  have hFail : DefinableSetOf S.Definable {p : P | ∃ e > 0, ¬ good p e} :=
    S.definable_existsPositive (S.definable_compl hGoodRadius)
  have hIn : DefinableSetOf S.Definable {p : P | p.1 ∈ A} :=
    S.definable_preimage_coordinateEmbedding (Fin.castAddEmb n) hA
  have hGood : DefinableSetOf S.Definable
      ({p : P | p.1 ∈ A} ∩ {p : P | ∃ e > 0, ¬ good p e}ᶜ) :=
    S.definable_inter hIn (S.definable_compl hFail)
  convert hGood using 1
  ext p
  change (p.1 ∈ A ∧ HasFDerivWithinAt f (coordinateLinearMap p.2) A p.1) ↔
    p.1 ∈ A ∧ ¬ ∃ e > 0, ¬ good p e
  apply and_congr_right
  intro hp
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [not_exists, not_and, not_not]
  simp only [good, hp, true_and, Metric.mem_nhdsWithin_iff, Filter.Eventually, map_sub,
    coordinateLinearMap_eq_dotProduct, ← dist_eq_norm, Real.dist_eq, bad]
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  refine exists_congr fun d => and_congr_right fun _ => ?_
  constructor
  · intro h
    rintro ⟨z, hz, hdz, hBad⟩
    exact (not_lt_of_ge (h ⟨hdz, hz⟩)) hBad
  · intro h z hz
    exact le_of_not_gt fun hBad => h ⟨z, hz.2, hz.1, hBad⟩

/-- On an open definable domain, the ordinary scalar differential is definable
as a relation in the point and the coordinate gradient. -/
theorem definableHasFDerivAt (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable
      {p : Rn n × Rn n | p.1 ∈ A ∧ HasFDerivAt f (coordinateLinearMap p.2) p.1} := by
  convert S.definableHasFDerivWithinAt hA hf using 1
  ext p
  apply and_congr_right
  intro hp
  exact ⟨HasFDerivAt.hasFDerivWithinAt, fun h => h.hasFDerivAt (hOpen.mem_nhds hp)⟩

/-- The differentiability locus of a definable scalar map on an open domain is definable. -/
theorem definableDifferentiableAt (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) : S.Definable {x ∈ A | DifferentiableAt ℝ f x} := by
  have h : S.Definable {x | ∃ a : Rn n, x ∈ A ∧ HasFDerivAt f (coordinateLinearMap a) x} :=
    S.definable_existsLast (P := fun x a => x ∈ A ∧ HasFDerivAt f (coordinateLinearMap a) x)
      (S.definableHasFDerivAt hA hOpen hf)
  convert h using 1
  ext x
  change (x ∈ A ∧ DifferentiableAt ℝ f x) ↔ ∃ a : Rn n, x ∈ A ∧ HasFDerivAt f (coordinateLinearMap a) x
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨coordinateGradient f x, hx, ?_⟩
    rw [coordinateLinearMap_coordinateGradient]
    exact hd.hasFDerivAt
  · rintro ⟨a, hx, hd⟩
    exact ⟨hx, hd.differentiableAt⟩

/-- The coordinate gradient of a scalar definable function is definable
on its differentiability locus in an open definable domain. -/
theorem definableCoordinateGradient (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {f : Rn n → ℝ} (hA : S.Definable A) (hOpen : IsOpen A)
    (hf : S.DefinableMap A f) :
    S.DefinableMap {x ∈ A | DifferentiableAt ℝ f x} (coordinateGradient f) := by
  change DefinableSetOf S.Definable (rawGraph {x ∈ A | DifferentiableAt ℝ f x} (coordinateGradient f))
  convert S.definableHasFDerivAt hA hOpen hf using 1
  ext p
  change ((p.1 ∈ A ∧ DifferentiableAt ℝ f p.1) ∧ p.2 = coordinateGradient f p.1) ↔
    p.1 ∈ A ∧ HasFDerivAt f (coordinateLinearMap p.2) p.1
  constructor
  · rintro ⟨⟨hx, hd⟩, ha⟩
    refine ⟨hx, ?_⟩
    rw [ha, coordinateLinearMap_coordinateGradient]
    exact hd.hasFDerivAt
  · rintro ⟨hx, hd⟩
    refine ⟨⟨hx, hd.differentiableAt⟩, funext fun i => ?_⟩
    rw [coordinateGradient, hd.fderiv, coordinateLinearMap_single]

end LeanOMIN.OMinStructure
