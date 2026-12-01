import LeanOMIN.Chapter2.ContinuityLocus

open Set Filter Topology

namespace LeanOMIN.OMinStructure

/-- An eventual condition within a definable family is definable in its parameters
when the center of the neighborhood is also a definable function of the parameters. -/
theorem definableEventuallyWithinAt (S : OMinStructure) {m : ℕ} {center : Rn m → ℝ}
    (hc : S.DefinableMap univ center) {D E : Set (Rn m × ℝ)}
    (hD : DefinableSetOf S.Definable D) (hE : DefinableSetOf S.Definable E) :
    S.Definable {x | ∀ᶠ y in 𝓝[{y | (x, y) ∈ D}] (center x), (x, y) ∈ E} := by
  let T := (Rn m × ℝ) × ℝ
  let base (p : T) := p.1.1
  let radius (p : T) := p.1.2
  let point (p : T) := p.2
  have hbase : S.DefinableMap (univ : Set T) base :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 2) S.definable_univ
  have hradius : S.DefinableMap (univ : Set T) radius :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.last m))
  have hpoint : S.DefinableMap (univ : Set T) point :=
    S.definableCoordinateEval (Fin.last (m + 1))
  have hcenter := S.definable_comp hbase hc (mapsTo_univ _ _)
  have habs : S.DefinableMap (univ : Set T) (fun p => |point p - center (base p)|) :=
    S.definable_comp (definableMap_sub hpoint hcenter) S.definableAbs (mapsTo_univ _ _)
  have hnear := S.definable_lt_of_definableMaps habs hradius
  have hbadPair := S.definable_preimageOn (S.definableMap_prodMk hbase hpoint)
    (B := D ∩ Eᶜ) (S.definable_inter hD (S.definable_compl hE))
  have hbad : DefinableSetOf S.Definable
      {p : T | ((base p, point p) ∈ D ∧ (base p, point p) ∉ E) ∧
        |point p - center (base p)| < radius p} := by
    simpa only [mem_univ, true_and] using S.definable_inter hbadPair hnear
  let bad (x : Rn m) (r : ℝ) := ∃ y, ((x, y) ∈ D ∧ (x, y) ∉ E) ∧ |y - center x| < r
  have hbadRadius : DefinableSetOf S.Definable {p : Rn m × ℝ | bad p.1 p.2} :=
    S.definable_existsLast hbad
  have hgood : S.Definable {x | ∃ r > 0, ¬ bad x r} :=
    S.definable_existsPositive (P := fun x r => ¬ bad x r) (S.definable_compl hbadRadius)
  convert hgood using 1
  ext x
  change {y | (x, y) ∈ E} ∈ 𝓝[{y | (x, y) ∈ D}] (center x) ↔ ∃ r > 0, ¬ bad x r
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    refine ⟨r, hr, ?_⟩
    rintro ⟨y, ⟨hyD, hyE⟩, hy⟩
    exact hyE (hsub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hy, hyD⟩)
  · rintro ⟨r, hr, hno⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    by_contra hyE
    exact hno ⟨y, ⟨hy.2, hyE⟩, by simpa only [Metric.mem_ball, Real.dist_eq] using hy.1⟩

/-- Real limits in definable one-parameter families form a definable relation. -/
theorem definableParametricLimitGraph (S : OMinStructure) {m : ℕ} {center : Rn m → ℝ}
    (hc : S.DefinableMap univ center) {D : Set (Rn m × ℝ)} {f : Rn m × ℝ → ℝ}
    (hD : DefinableSetOf S.Definable D) (hf : S.DefinableMap D f) :
    DefinableSetOf S.Definable {p : Rn m × ℝ |
      Tendsto (fun y => f (p.1, y)) (𝓝[{y | (p.1, y) ∈ D}] (center p.1)) (𝓝 p.2)} := by
  let base (z : Rn (m + 2)) : Rn m := z ∘ Fin.castAdd 2
  let T := Rn (m + 2) × ℝ
  let pair (p : T) := (base p.1, p.2)
  let value (p : T) := p.1 (Fin.castAdd 1 (Fin.last m))
  let epsilon (p : T) := p.1 (Fin.last (m + 1))
  have hbase : S.DefinableMap (univ : Set (Rn (m + 2))) base :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 2) S.definable_univ
  have hcenter := S.definable_comp hbase hc (mapsTo_univ _ _)
  have hpair : S.DefinableMap (univ : Set T) pair :=
    S.definableMap_prodMk
      (S.definableMap_coordinateEmbedding ((Fin.castAddEmb 2).trans (Fin.castAddEmb 1)) S.definable_univ)
      (S.definableCoordinateEval (Fin.last (m + 2)))
  have hvalue : S.DefinableMap (univ : Set T) value :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.castAdd 1 (Fin.last m)))
  have hepsilon : S.DefinableMap (univ : Set T) epsilon :=
    S.definableCoordinateEval (Fin.castAdd 1 (Fin.last (m + 1)))
  let D' := {p : T | pair p ∈ D}
  have hD' : DefinableSetOf S.Definable D' := by
    simpa only [D', mem_univ, true_and] using S.definable_preimageOn hpair hD
  have hpair' := S.definable_restrict (subset_univ D') hD' hpair
  have hdiv : S.DefinableMap D' (fun p => f (pair p)) := S.definable_comp hpair' hf (fun _ hp => hp)
  have hvalue' := S.definable_restrict (subset_univ D') hD' hvalue
  have hAbs : S.DefinableMap D' (fun p => |f (pair p) - value p|) :=
    S.definable_comp (definableMap_sub hdiv hvalue') S.definableAbs (mapsTo_univ _ _)
  let E := {p : T | p ∈ D' ∧ |f (pair p) - value p| < epsilon p}
  have hE : DefinableSetOf S.Definable E :=
    S.definable_lt_of_definableMaps hAbs (S.definable_restrict (subset_univ D') hD' hepsilon)
  let test (p : Rn m × ℝ) (e : ℝ) :=
    ∀ᶠ y in 𝓝[{y | (p.1, y) ∈ D}] (center p.1), |f (p.1, y) - p.2| < e
  have hTest : DefinableSetOf S.Definable {p : (Rn m × ℝ) × ℝ | test p.1 p.2} := by
    have h := S.definableEventuallyWithinAt hcenter hD' hE
    change S.Definable (encodeSet ((Rn m × ℝ) × ℝ) _)
    convert h using 1
    ext z
    change test (base z, z (Fin.castAdd 1 (Fin.last m))) (z (Fin.last (m + 1))) ↔
      ∀ᶠ y in 𝓝[{y | (z, y) ∈ D'}] (center (base z)),
        (z, y) ∈ D' ∧ |f (pair (z, y)) - value (z, y)| < epsilon (z, y)
    have hmem : ∀ᶠ y in 𝓝[{y | (z, y) ∈ D'}] (center (base z)), (z, y) ∈ D' := self_mem_nhdsWithin
    exact ⟨fun ht => hmem.and ht, fun ht => ht.mono (fun _ hy => hy.2)⟩
  have hFail : DefinableSetOf S.Definable {p : Rn m × ℝ | ∃ e > 0, ¬ test p e} :=
    S.definable_existsPositive (P := fun p e => ¬ test p e) (S.definable_compl hTest)
  have hGood : DefinableSetOf S.Definable {p : Rn m × ℝ | ¬ ∃ e > 0, ¬ test p e} :=
    S.definable_compl hFail
  convert hGood using 1
  ext p
  simp only [mem_setOf_eq, Metric.tendsto_nhds, Real.dist_eq, not_exists, not_and, not_not, test]

end LeanOMIN.OMinStructure
