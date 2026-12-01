import LeanOMIN.Chapter6.ParametricLimits
import LeanOMIN.Chapter6.SecantSlope

open Set Filter Topology

namespace LeanOMIN

/-- Approach `x` along distinct secant endpoints in `A` satisfying the relation `R`. -/
def secantApproach (A : Set ℝ) (R : Set (ℝ × ℝ)) (x : ℝ) : Filter ℝ :=
  𝓝[{y | (x, y) ∈ secantDomain A ∧ (x, y) ∈ R}] x

theorem secantApproach_univ {A : Set ℝ} {x : ℝ} (hx : x ∈ A) :
    secantApproach A univ x = 𝓝[A \ {x}] x := by
  have he : {y | (x, y) ∈ secantDomain A ∧ (x, y) ∈ univ} = A \ {x} := by
    ext y
    simp [secantDomain, hx]
  rw [secantApproach, he]

namespace OMinStructure

private theorem definableEventually_secantSlope (S : OMinStructure) {m : ℕ} (i : Fin m)
    {A : Set ℝ} {f : ℝ → ℝ} {R : Set (ℝ × ℝ)} {G : Set (Rn m × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f)
    (hR : DefinableSetOf S.Definable R) (hG : DefinableSetOf S.Definable G) :
    S.Definable {x | ∀ᶠ y in secantApproach A R (x i), (x, slope f (x i) y) ∈ G} := by
  let T := Rn m × ℝ
  let pair (p : T) := (p.1 i, p.2)
  have hbase : S.DefinableMap (univ : Set T) Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) S.definable_univ
  have hcenter : S.DefinableMap (univ : Set (Rn m)) (fun x => x i) := S.definableCoordinateEval i
  have hpair : S.DefinableMap (univ : Set T) pair :=
    S.definableMap_prodMk (S.definableCoordinateEval (Fin.castAdd 1 i))
      (S.definableCoordinateEval (Fin.last m))
  let D := {p : T | pair p ∈ secantDomain A ∧ pair p ∈ R}
  have hD : DefinableSetOf S.Definable D := by
    simpa only [D, mem_univ, true_and] using
      S.definable_preimageOn hpair (B := secantDomain A ∩ R) (S.definable_inter (S.definableSecantDomain hA) hR)
  have hs : S.DefinableMap D (fun p => slope f (p.1 i) p.2) :=
    S.definable_comp (S.definable_restrict (subset_univ D) hD hpair)
      (S.definableMap_secantSlope hA hf) (fun _ hp => hp.1)
  let E := {p : T | p ∈ D ∧ (p.1, slope f (p.1 i) p.2) ∈ G}
  have hE : DefinableSetOf S.Definable E :=
    S.definable_preimageOn (S.definableMap_prodMk (S.definable_restrict (subset_univ D) hD hbase) hs) hG
  convert S.definableEventuallyWithinAt hcenter hD hE using 1
  ext x
  change (∀ᶠ y in secantApproach A R (x i), (x, slope f (x i) y) ∈ G) ↔
    (∀ᶠ y in secantApproach A R (x i), (x, y) ∈ D ∧ (x, slope f (x i) y) ∈ G)
  have hD' : ∀ᶠ y in secantApproach A R (x i), (x, y) ∈ D := self_mem_nhdsWithin
  exact ⟨fun h => hD'.and h, fun h => h.mono (fun _ hy => hy.2)⟩

/-- The real-valued limits of the secant slope form a definable relation. -/
theorem definableSecantLimitGraph (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) (hR : DefinableSetOf S.Definable R) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | p.1 ∈ A ∧ Tendsto (slope f p.1) (secantApproach A R p.1) (𝓝 p.2)} := by
  let G := {p : Rn 3 × ℝ | |p.2 - p.1 1| < p.1 2}
  have hD : S.DefinableMap (univ : Set (Rn 3 × ℝ)) (fun p => p.2 - p.1 1) :=
    definableMap_sub (S.definableCoordinateEval (3 : Fin 4)) (S.definableCoordinateEval (1 : Fin 4))
  have hAbs : S.DefinableMap (univ : Set (Rn 3 × ℝ)) (fun p => |p.2 - p.1 1|) :=
    S.definable_comp hD S.definableAbs (mapsTo_univ _ _)
  have hEps : S.DefinableMap (univ : Set (Rn 3 × ℝ)) (fun p => p.1 2) :=
    S.definableCoordinateEval (2 : Fin 4)
  have hG : DefinableSetOf S.Definable G := by
    simpa only [G, mem_univ, true_and] using S.definable_lt_of_definableMaps hAbs hEps
  let test (p : ℝ × ℝ) (e : ℝ) :=
    ∀ᶠ y in secantApproach A R p.1, |slope f p.1 y - p.2| < e
  have hEv : DefinableSetOf S.Definable {p : (ℝ × ℝ) × ℝ | test p.1 p.2} :=
    S.definableEventually_secantSlope (0 : Fin 3) hA hf hR hG
  have hFail : DefinableSetOf S.Definable {p : ℝ × ℝ | ∃ e > 0, ¬ test p e} :=
    S.definable_existsPositive (P := fun p e => ¬ test p e) (S.definable_compl hEv)
  have hGood : DefinableSetOf S.Definable ((A ×ˢ (univ : Set ℝ)) ∩ {p | ∃ e > 0, ¬ test p e}ᶜ) :=
    S.definable_inter (S.definable_prod hA S.definable_univ) (S.definable_compl hFail)
  convert hGood using 1
  ext p
  change (p.1 ∈ A ∧ Tendsto (slope f p.1) (secantApproach A R p.1) (𝓝 p.2)) ↔
    (p.1 ∈ A ∧ p.2 ∈ univ) ∧ ¬ ∃ e > 0, ¬ test p e
  simp only [mem_univ, and_true, Metric.tendsto_nhds, Real.dist_eq, not_exists, not_and, not_not, test]

private theorem definableSecantLimitAllThresholds (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    {R : Set (ℝ × ℝ)} {P : ℝ → ℝ → Prop}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) (hR : DefinableSetOf S.Definable R)
    (hP : DefinableSetOf S.Definable {p : ℝ × ℝ | P p.1 p.2}) :
    DefinableSetOf S.Definable {x ∈ A | ∀ t : ℝ, ∀ᶠ y in secantApproach A R x, P t (slope f x y)} := by
  let G := {p : Rn 2 × ℝ | P (p.1 1) p.2}
  have hG : DefinableSetOf S.Definable G :=
    S.definable_preimage_coordinateEmbedding (Fin.natAddEmb 1) hP
  let test (x t : ℝ) := ∀ᶠ y in secantApproach A R x, P t (slope f x y)
  have hEv : DefinableSetOf S.Definable {p : ℝ × ℝ | test p.1 p.2} :=
    S.definableEventually_secantSlope (0 : Fin 2) hA hf hR hG
  have hFail : DefinableSetOf S.Definable {x : ℝ | ∃ t, ¬ test x t} :=
    S.definable_existsLast (P := fun x t => ¬ test x t) (S.definable_compl hEv)
  have hGood : DefinableSetOf S.Definable (A ∩ {x : ℝ | ∃ t, ¬ test x t}ᶜ) :=
    S.definable_inter hA (S.definable_compl hFail)
  convert hGood using 1
  ext x
  simp [test]

/-- The locus where the secant slope tends to positive infinity is definable. -/
theorem definableSecantLimitTop (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) (hR : DefinableSetOf S.Definable R) :
    DefinableSetOf S.Definable
      {x ∈ A | Tendsto (fun y => (slope f x y : EReal)) (secantApproach A R x) (𝓝 ⊤)} := by
  have h := S.definableSecantLimitAllThresholds hA hf hR (P := fun t v => t < v) S.definable_lt
  simpa only [EReal.tendsto_nhds_top_iff_real, EReal.coe_lt_coe_iff] using h

/-- The locus where the secant slope tends to negative infinity is definable. -/
theorem definableSecantLimitBot (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) (hR : DefinableSetOf S.Definable R) :
    DefinableSetOf S.Definable
      {x ∈ A | Tendsto (fun y => (slope f x y : EReal)) (secantApproach A R x) (𝓝 ⊥)} := by
  have h := S.definableSecantLimitAllThresholds hA hf hR (P := fun t v => v < t)
    (S.definable_lt_coordinates (1 : Fin 2) 0)
  simpa only [EReal.tendsto_nhds_bot_iff_real, EReal.coe_lt_coe_iff] using h

/-- Coste 6.1 over the reals. For either side, the finite derivative graph and
the two infinite derivative loci are definable on an open definable domain. -/
theorem definableOneSidedDerivatives (S : OMinStructure) (left : Bool) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    let F (x : ℝ) := 𝓝[if left then Iio x else Ioi x] x
    DefinableSetOf S.Definable {p : ℝ × ℝ | p.1 ∈ A ∧ Tendsto (slope f p.1) (F p.1) (𝓝 p.2)} ∧
    DefinableSetOf S.Definable {x ∈ A | Tendsto (fun y => (slope f x y : EReal)) (F x) (𝓝 ⊤)} ∧
    DefinableSetOf S.Definable {x ∈ A | Tendsto (fun y => (slope f x y : EReal)) (F x) (𝓝 ⊥)} := by
  let F (x : ℝ) := 𝓝[if left then Iio x else Ioi x] x
  let R := {p : ℝ × ℝ | if left then p.2 < p.1 else p.1 < p.2}
  have hR : DefinableSetOf S.Definable R := by
    cases left
    · exact S.definable_lt
    · exact S.definable_lt_coordinates (1 : Fin 2) 0
  have hFilter {x : ℝ} (hx : x ∈ A) : secantApproach A R x = F x := by
    let B := if left then Iio x else Ioi x
    have he : {y | (x, y) ∈ secantDomain A ∧ (x, y) ∈ R} = A ∩ B := by
      ext y
      cases left
      · change (x ∈ A ∧ y ∈ A ∧ y ≠ x) ∧ x < y ↔ y ∈ A ∧ x < y
        exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h => ⟨⟨hx, h.1, h.2.ne'⟩, h.2⟩⟩
      · change (x ∈ A ∧ y ∈ A ∧ y ≠ x) ∧ y < x ↔ y ∈ A ∧ y < x
        exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h => ⟨⟨hx, h.1, h.2.ne⟩, h.2⟩⟩
    rw [secantApproach, he, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hOpen.mem_nhds hx))]
  refine ⟨?_, ?_, ?_⟩
  · convert S.definableSecantLimitGraph hA hf hR using 1
    ext p
    exact and_congr_right (fun hp => by rw [hFilter hp])
  · convert S.definableSecantLimitTop hA hf hR using 1
    ext x
    exact and_congr_right (fun hx => by rw [hFilter hx])
  · convert S.definableSecantLimitBot hA hf hR using 1
    ext x
    exact and_congr_right (fun hx => by rw [hFilter hx])

/-- A definable real function has a definable relative derivative relation. -/
theorem definableHasDerivWithinAt (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | p.1 ∈ A ∧ HasDerivWithinAt f p.2 A p.1} := by
  have h := S.definableSecantLimitGraph hA hf (R := univ) S.definable_univ
  convert h using 1
  ext p
  apply and_congr_right
  intro hp
  rw [hasDerivWithinAt_iff_tendsto_slope, secantApproach_univ hp]

/-- The derivative relation on an open definable domain is definable. -/
theorem definableHasDerivAt (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {p : ℝ × ℝ | p.1 ∈ A ∧ HasDerivAt f p.2 p.1} := by
  convert S.definableHasDerivWithinAt hA hf using 1
  ext p
  apply and_congr_right
  intro hp
  exact ⟨HasDerivAt.hasDerivWithinAt, fun h => h.hasDerivAt (hOpen.mem_nhds hp)⟩

/-- Differentiability is a definable condition inside an open definable domain. -/
theorem definableDifferentiableAtLocus (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    DefinableSetOf S.Definable {x ∈ A | DifferentiableAt ℝ f x} := by
  have h := S.definable_existsLast (P := fun x d => x ∈ A ∧ HasDerivAt f d x)
    (S.definableHasDerivAt hA hOpen hf)
  convert h using 1
  ext x
  exact ⟨fun h => ⟨deriv f x, h.1, h.2.hasDerivAt⟩, fun ⟨_, hx, hd⟩ => ⟨hx, hd.differentiableAt⟩⟩

/-- The derivative is definable on the differentiability locus of an open definable domain. -/
theorem definableMap_deriv (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hOpen : IsOpen A) (hf : S.DefinableMap A f) :
    S.DefinableMap {x ∈ A | DifferentiableAt ℝ f x} (deriv f) := by
  have he : rawGraph {x ∈ A | DifferentiableAt ℝ f x} (deriv f) =
      {p : ℝ × ℝ | p.1 ∈ A ∧ HasDerivAt f p.2 p.1} := by
    ext ⟨x, d⟩
    change ((x ∈ A ∧ DifferentiableAt ℝ f x) ∧ d = deriv f x) ↔ x ∈ A ∧ HasDerivAt f d x
    constructor
    · rintro ⟨⟨hx, hf⟩, rfl⟩
      exact ⟨hx, hf.hasDerivAt⟩
    · rintro ⟨hx, hd⟩
      exact ⟨⟨hx, hd.differentiableAt⟩, hd.deriv.symm⟩
  change DefinableSetOf S.Definable (rawGraph _ _)
  rw [he]
  exact S.definableHasDerivAt hA hOpen hf

end OMinStructure

end LeanOMIN
