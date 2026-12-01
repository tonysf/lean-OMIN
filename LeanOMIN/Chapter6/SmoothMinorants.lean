import LeanOMIN.Chapter6.OneVariableSmoothness
import LeanOMIN.Chapter6.SmoothExhaustion
import LeanOMIN.Chapter2.VerticalMonotonicity

open Set Function Filter
open scoped Topology

namespace LeanOMIN

open OMinStructure

namespace DefinableSmoothExhaustion

variable {S : OMinStructure} {k n : ℕ} {U : Set (Rn n)}

/-- Coste 6.12 with a smooth exhaustion. A definable function bounded below by
positive constants on compact sublevels has a positive definable smooth minorant. -/
theorem exists_positive_minorant (E : DefinableSmoothExhaustion S k U) {ψ : Rn n → ℝ}
    (hψ : S.DefinableMap U ψ)
    (hLower : ∀ r : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, E.energy x ≤ r → c ≤ ψ x) :
    ∃ ε : Rn n → ℝ, S.DefinableMap U ε ∧ ContDiffOn ℝ k ε U ∧
      ∀ x ∈ U, 0 < ε x ∧ ε x < ψ x := by
  rcases U.eq_empty_or_nonempty with hEmpty | ⟨p, hp⟩
  · exact ⟨fun _ => 1, S.definable_const U 1 E.definable_domain, contDiffOn_const,
      fun x hx => False.elim (by rwa [hEmpty] at hx)⟩
  let r₀ := E.energy p
  let D₀ := (univ : Set (Rn 1)) ×ˢ U
  let D := D₀ \ {q ∈ D₀ | rn1ToScalar q.1 < E.energy q.2}
  let R := (fun q : Rn 1 × Rn n => (q.1, -ψ q.2)) '' D
  let I := {t : Rn 1 | r₀ < rn1ToScalar t}
  let μ (r : ℝ) := -sSup {t : ℝ | (scalarToRn1 r, t) ∈ R}
  have hD₀ : DefinableSetOf S.Definable D₀ := S.definable_prod S.definable_univ E.definable_domain
  have hThreshold : S.DefinableMap D₀ (fun q => rn1ToScalar q.1) :=
    S.definable_restrict (subset_univ D₀) hD₀ (S.definableCoordinateEval (Fin.castAdd n 0))
  have hSecond : S.DefinableMap D₀ Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb 1) hD₀
  have hSecondMap : MapsTo Prod.snd D₀ U := fun _ hq => hq.2
  have hEnergy := S.definable_comp hSecond E.definable_energy hSecondMap
  have hD : DefinableSetOf S.Definable D :=
    S.definable_inter hD₀ (S.definable_compl (S.definable_lt_of_definableMaps hThreshold hEnergy))
  have hFirst : S.DefinableMap D Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hD
  have hψD : S.DefinableMap D (fun q => ψ q.2) :=
    S.definable_restrict diff_subset hD (S.definable_comp hSecond hψ hSecondMap)
  have hR : DefinableSetOf S.Definable R := S.definable_image (S.definableMap_prodMk hFirst (definableMap_neg hψD))
  have hFiber (r : Rn 1) : {t : ℝ | (r, t) ∈ R} = (fun x => -ψ x) '' {x ∈ U | E.energy x ≤ rn1ToScalar r} := by
    ext t
    constructor
    · rintro ⟨⟨s, x⟩, hq, he⟩
      have hsr : s = r := congrArg Prod.fst he
      subst s
      refine ⟨x, ⟨hq.1.2, le_of_not_gt (fun h => hq.2 ⟨hq.1, h⟩)⟩, congrArg Prod.snd he⟩
    · rintro ⟨x, ⟨hx, hEx⟩, rfl⟩
      exact ⟨(r, x), ⟨⟨mem_univ _, hx⟩, fun h => (not_lt_of_ge hEx) h.2⟩, rfl⟩
  have hNE (r : Rn 1) (hr : r ∈ I) : {t : ℝ | (r, t) ∈ R}.Nonempty := by
    rw [hFiber]
    exact ⟨-ψ p, p, ⟨hp, le_of_lt hr⟩, rfl⟩
  have hBdd (r : Rn 1) : BddAbove {t : ℝ | (r, t) ∈ R} := by
    obtain ⟨c, _, hc⟩ := hLower (rn1ToScalar r)
    rw [hFiber]
    exact ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc x hx.1 hx.2)⟩
  have hI : S.Definable I := S.definableIoi r₀
  have hSup := S.definableFiberSup hR hI hNE (fun r _ => hBdd r)
  have hScalar : S.DefinableMap (Ioi r₀) scalarToRn1 := by
    apply (S.definableMap_scalarToRn1_iff).mpr
    simpa only [one_mul, add_zero, comp_id, rn1ToScalar_scalarToRn1] using
      S.definable_restrict (subset_univ (Ioi r₀)) (S.definableIoi r₀) (S.definableRealAffine 1 0)
  have hMap : MapsTo scalarToRn1 (Ioi r₀) I := by
    intro r hr
    change r₀ < rn1ToScalar (scalarToRn1 r)
    rwa [rn1ToScalar_scalarToRn1]
  have hNegSup : S.DefinableMap I (fun x => -sSup {t : ℝ | (x, t) ∈ R}) := definableMap_neg hSup
  have hμ : S.DefinableMap (Ioi r₀) μ := S.definable_comp (f := scalarToRn1)
    (g := fun z => -sSup {t : ℝ | (z, t) ∈ R}) hScalar hNegSup hMap
  have hμPositive (r : ℝ) (hr : r₀ < r) : 0 < μ r := by
    obtain ⟨c, hc, hcl⟩ := hLower r
    have hLe : sSup {t : ℝ | (scalarToRn1 r, t) ∈ R} ≤ -c := by
      apply csSup_le (hNE _ (hMap hr))
      rw [hFiber, rn1ToScalar_scalarToRn1]
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hcl x hx.1 hx.2)
    change 0 < -sSup {t : ℝ | (scalarToRn1 r, t) ∈ R}
    linarith
  have hμLower (r : ℝ) (x : Rn n) (hx : x ∈ U) (hxr : E.energy x ≤ r) : μ r ≤ ψ x := by
    have hMem : -ψ x ∈ {t : ℝ | (scalarToRn1 r, t) ∈ R} := by
      rw [hFiber, rn1ToScalar_scalarToRn1]
      exact ⟨x, ⟨hx, hxr⟩, rfl⟩
    simpa only [μ, neg_neg] using neg_le_neg (le_csSup (hBdd _) hMem)
  obtain ⟨B, hFin, _, hSmooth⟩ := S.exists_finite_contDiffOn k (S.definableIoi r₀) isOpen_Ioi hμ
  obtain ⟨b, hb⟩ := hFin.bddAbove
  let a := max b (max r₀ 0)
  let τ (x : Rn n) := a + 1 + E.energy x ^ 2
  have hTail : Ioi a ⊆ Ioi r₀ \ B := by
    intro r hr
    have hba : b ≤ a := le_max_left _ _
    have hra : r₀ ≤ a := (le_max_left r₀ 0).trans (le_max_right _ _)
    exact ⟨hra.trans_lt hr, fun h => (not_le_of_gt (hba.trans_lt hr)) (hb h)⟩
  have hτMaps : MapsTo τ U (Ioi a) := by
    intro x _
    change a < a + 1 + E.energy x ^ 2
    linarith [sq_nonneg (E.energy x)]
  have hτMajor (x : Rn n) : E.energy x ≤ τ x := by
    have ha : 0 ≤ a := (le_max_right r₀ 0).trans (le_max_right _ _)
    dsimp [τ]
    nlinarith [sq_nonneg (E.energy x - 1 / 2)]
  have hτDef : S.DefinableMap U τ := by
    simpa only [τ, pow_two] using definableMap_add
      (S.definable_const U (a + 1) E.definable_domain) (definableMap_mul E.definable_energy E.definable_energy)
  have hτSmooth : ContDiffOn ℝ k τ U := contDiffOn_const.add (E.contDiffOn_energy.pow 2)
  have hμτDef : S.DefinableMap U (μ ∘ τ) :=
    S.definable_comp hτDef hμ (hτMaps.mono_right (hTail.trans diff_subset))
  have hμτSmooth : ContDiffOn ℝ k (μ ∘ τ) U := hSmooth.comp hτSmooth (hτMaps.mono_right hTail)
  refine ⟨fun x => μ (τ x) * (1 / 2), ?_, hμτSmooth.mul contDiffOn_const, ?_⟩
  · exact definableMap_mul hμτDef (S.definable_const U (1 / 2) E.definable_domain)
  · intro x hx
    have hPos := hμPositive (τ x) (hTail (hτMaps hx)).1
    have hLower := hμLower (τ x) x hx (hτMajor x)
    constructor <;> linarith

/-- A positive continuous definable function on the domain of a smooth
exhaustion has a positive definable smooth minorant. -/
theorem exists_positive_minorant_of_continuousOn (E : DefinableSmoothExhaustion S k U)
    {ψ : Rn n → ℝ} (hψ : S.DefinableMap U ψ) (hc : ContinuousOn ψ U) (hp : ∀ x ∈ U, 0 < ψ x) :
    ∃ ε : Rn n → ℝ, S.DefinableMap U ε ∧ ContDiffOn ℝ k ε U ∧
      ∀ x ∈ U, 0 < ε x ∧ ε x < ψ x := by
  apply E.exists_positive_minorant hψ
  intro r
  let K := {x ∈ U | E.energy x ≤ r}
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, zero_lt_one, fun x hx hxE => False.elim ?_⟩
    have hxK : x ∈ K := ⟨hx, hxE⟩
    rwa [he] at hxK
  · obtain ⟨z, hz, hzM⟩ := (E.isCompact_sublevel r).exists_isMinOn hne (hc.mono fun _ hx => hx.1)
    exact ⟨ψ z, hp z hz.1, fun _ hx hxE => hzM ⟨hx, hxE⟩⟩

/-- Local positive lower bounds suffice to construct a smooth minorant. -/
theorem exists_positive_minorant_of_locally_bounded_below (E : DefinableSmoothExhaustion S k U)
    {ψ : Rn n → ℝ} (hψ : S.DefinableMap U ψ)
    (hLocal : ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[U] x, c ≤ ψ y) :
    ∃ ε : Rn n → ℝ, S.DefinableMap U ε ∧ ContDiffOn ℝ k ε U ∧
      ∀ x ∈ U, 0 < ε x ∧ ε x < ψ x := by
  apply E.exists_positive_minorant hψ
  intro r
  let Positive := {c : ℝ // 0 < c}
  letI : Nonempty Positive := ⟨⟨1, zero_lt_one⟩⟩
  let V (c : Positive) := interior {x | x ∈ U → (c : ℝ) ≤ ψ x}
  have hCover : {x ∈ U | E.energy x ≤ r} ⊆ ⋃ c : Positive, V c := by
    rintro x ⟨hx, _⟩
    obtain ⟨c, hc, hNear⟩ := hLocal x hx
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp hNear)⟩
  have hDirected : Directed (· ⊆ ·) V := by
    intro a b
    let c : Positive := ⟨min a.val b.val, lt_min a.property b.property⟩
    refine ⟨c, interior_mono ?_, interior_mono ?_⟩
    · exact fun _ hx hU => (min_le_left _ _).trans (hx hU)
    · exact fun _ hx hU => (min_le_right _ _).trans (hx hU)
  obtain ⟨c, hc⟩ := (E.isCompact_sublevel r).elim_directed_cover V (fun _ => isOpen_interior) hCover hDirected
  exact ⟨c.val, c.property, fun x hx hxE => interior_subset (hc ⟨hx, hxE⟩) hx⟩

end DefinableSmoothExhaustion

/-- Coste 6.12 for a closed definable carrier. Its smooth minorant exists
for every finite order under local positive lower bounds. -/
theorem OMinStructure.exists_positive_smooth_minorant_of_isClosed (S : OMinStructure)
    (k : ℕ) {n : ℕ} {U : Set (Rn n)} {ψ : Rn n → ℝ} (hU : S.Definable U)
    (hClosed : IsClosed U) (hψ : S.DefinableMap U ψ)
    (hLocal : ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[U] x, c ≤ ψ y) :
    ∃ ε : Rn n → ℝ, S.DefinableMap U ε ∧ ContDiffOn ℝ k ε U ∧
      ∀ x ∈ U, 0 < ε x ∧ ε x < ψ x :=
  (DefinableSmoothExhaustion.of_isClosed S k hU hClosed).exists_positive_minorant_of_locally_bounded_below hψ hLocal

end LeanOMIN
