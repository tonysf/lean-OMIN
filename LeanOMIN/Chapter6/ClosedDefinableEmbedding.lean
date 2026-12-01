import LeanOMIN.Chapter6.ClosedSetEquation
import LeanOMIN.Chapter6.SmoothMinorants

open Set Function Filter
open scoped Topology

namespace LeanOMIN

namespace OMinStructure

/-- Coste 6.18. A locally closed definable set is the prefix projection of a
closed definable graph whose height is smooth off the missing boundary. -/
theorem exists_definable_closed_graph_of_isLocallyClosed (S : OMinStructure)
    (k : ℕ) {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) (hLocal : IsLocallyClosed A) :
    ∃ g : Rn n → ℝ, S.DefinableMap A g ∧ ContDiffOn ℝ k g (closure A \ A)ᶜ ∧
      IsClosed (graphCell A (scalarToRn1 ∘ g)) ∧ prefixProjection n 1 (graphCell A (scalarToRn1 ∘ g)) = A := by
  let Z := closure A \ A
  have hZ : S.Definable Z := S.definable_inter (S.definableClosure hA) (S.definable_compl hA)
  have hZClosed : IsClosed Z := by
    simpa only [Z, coborder, compl_compl] using hLocal.isOpen_coborder.isClosed_compl
  obtain ⟨f, hf, hfCont, hfDiff, _, hfZeros⟩ := S.exists_continuous_smooth_defining_equation k hZ hZClosed
  have hfNonzero (x : Rn n) (hx : x ∈ Zᶜ) : f x ≠ 0 :=
    fun h => hx (hfZeros ▸ (show x ∈ {y | f y = 0} from h))
  have hAZ : A ⊆ Zᶜ := fun _ hx hz => hz.2 hx
  let g (x : Rn n) := 1 / f x
  have hg : S.DefinableMap A g :=
    OMinStructure.definableMap_div (S.definable_const A 1 hA)
      (S.definable_restrict (subset_univ A) hA hf) (fun x hx => hfNonzero x (hAZ hx))
  have hgDiff : ContDiffOn ℝ k g Zᶜ := contDiffOn_const.div hfDiff hfNonzero
  refine ⟨g, hg, hgDiff, ?_, prefixProjection_graphCell A (scalarToRn1 ∘ g)⟩
  let base (z : Rn (n + 1)) := (splitAtEquiv n 1 z).1
  let height (z : Rn (n + 1)) := rn1ToScalar (splitAtEquiv n 1 z).2
  have hBase : Continuous base := continuous_pi fun i => continuous_apply (Fin.castAdd 1 i)
  have hHeight : Continuous height := continuous_apply (Fin.natAdd n 0)
  have hGraph : graphCell A (scalarToRn1 ∘ g) =
      base ⁻¹' closure A ∩ {z | height z * f (base z) = 1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hBaseA, hScalar⟩ := mem_graphCell.mp hz
      have hH : height z = g (base z) := by
        simpa only [height, base, comp_apply, rn1ToScalar_scalarToRn1] using congrArg rn1ToScalar hScalar
      refine ⟨subset_closure hBaseA, ?_⟩
      change height z * f (base z) = 1
      rw [hH]
      exact div_mul_cancel₀ 1 (hfNonzero _ (hAZ hBaseA))
    · rintro ⟨hCl, he⟩
      change height z * f (base z) = 1 at he
      have hF : f (base z) ≠ 0 := by
        intro hz
        simp only [hz, mul_zero, zero_ne_one] at he
      have hBaseA : base z ∈ A := by
        by_contra hNot
        have hZ : base z ∈ Z := ⟨hCl, hNot⟩
        rw [← hfZeros] at hZ
        exact hF hZ
      have hE : height z = g (base z) := (eq_div_iff hF).2 he
      refine mem_graphCell.mpr ⟨hBaseA, ?_⟩
      change (splitAtEquiv n 1 z).2 = scalarToRn1 (g (base z))
      rw [← scalarToRn1_rn1ToScalar (splitAtEquiv n 1 z).2]
      exact congrArg scalarToRn1 hE
  rw [hGraph]
  exact (isClosed_closure.preimage hBase).inter
    (isClosed_eq (hHeight.mul (hfCont.comp hBase)) continuous_const)

/-- A locally closed definable domain has a definable smooth exhaustion
of any finite order. Its energy includes the reciprocal of an equation
for the missing boundary. -/
theorem exists_smoothExhaustion_of_isLocallyClosed (S : OMinStructure) (k : ℕ)
    {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) (hLocal : IsLocallyClosed A) :
    Nonempty (DefinableSmoothExhaustion S k A) := by
  let Z := closure A \ A
  have hClosure : S.Definable (closure A) := S.definableClosure hA
  have hZ : S.Definable Z := S.definable_inter hClosure (S.definable_compl hA)
  have hZClosed : IsClosed Z := by
    simpa only [Z, coborder, compl_compl] using hLocal.isOpen_coborder.isClosed_compl
  obtain ⟨f, hf, hfCont, hfDiff, hfBounds, hZeros⟩ := S.exists_continuous_smooth_defining_equation k hZ hZClosed
  let U := {x ∈ closure A | 0 < f x}
  have hEq : U = A := by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      by_contra hn
      have h : x ∈ Z := ⟨hx, hn⟩
      rw [← hZeros] at h
      exact hp.ne' h
    · intro hx
      refine ⟨subset_closure hx, (hfBounds x).1.lt_of_ne ?_⟩
      intro he
      have hz : x ∈ Z := hZeros ▸ (show x ∈ {y | f y = 0} from he.symm)
      exact hz.2 hx
  let E₀ := DefinableSmoothExhaustion.of_isClosed S 0 hClosure isClosed_closure
  let E₁ := E₀.restrictPositive (S.definable_restrict (subset_univ _) hClosure hf)
    (contDiffOn_zero.mpr hfCont.continuousOn)
  have hUZ : U ⊆ Zᶜ := by
    rw [hEq]
    exact fun _ hx hz => hz.2 hx
  have hE : ContDiffOn ℝ k E₁.energy U := by
    change ContDiffOn ℝ k (fun x => dotProduct x x + 1 / f x) U
    exact (contDiff_dotProduct_self k).contDiffOn.add
      (contDiffOn_const.div (hfDiff.mono hUZ) (fun _ hx => hx.2.ne'))
  rw [← hEq]
  exact ⟨⟨E₁.definable_domain, E₁.energy, E₁.definable_energy, hE, E₁.energy_nonneg, E₁.isCompact_sublevel⟩⟩

/-- Local positive lower bounds on a locally closed definable set give a
positive definable minorant of any finite smoothness order. -/
theorem exists_positive_smooth_minorant_of_isLocallyClosed (S : OMinStructure)
    (k : ℕ) {n : ℕ} {A : Set (Rn n)} {ψ : Rn n → ℝ} (hA : S.Definable A)
    (hLocal : IsLocallyClosed A) (hψ : S.DefinableMap A ψ)
    (hLower : ∀ x ∈ A, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[A] x, c ≤ ψ y) :
    ∃ ε : Rn n → ℝ, S.DefinableMap A ε ∧ ContDiffOn ℝ k ε A ∧
      ∀ x ∈ A, 0 < ε x ∧ ε x < ψ x := by
  obtain ⟨E⟩ := S.exists_smoothExhaustion_of_isLocallyClosed k hA hLocal
  exact E.exists_positive_minorant_of_locally_bounded_below hψ hLower

end OMinStructure

namespace SmoothCellChart

/-- The carrier of a free-coordinate chart is locally closed. -/
theorem isLocallyClosed_carrier {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}
    (T : SmoothCellChart S k d A) : IsLocallyClosed A := by
  let U := T.coord ⁻¹' T.domain
  have hU : IsOpen U := T.isOpen_domain.preimage T.contDiff_coord.continuous
  have hMap : MapsTo T.coord U T.domain := fun _ hx => hx
  have hF : ContinuousOn (T.param ∘ T.coord) U :=
    T.contDiffOn_param.continuousOn.comp T.contDiff_coord.continuous.continuousOn hMap
  have he : {x : U | x.val ∈ A} = {x : U | T.param (T.coord x.val) = x.val} := by
    ext x
    change (x : Rn n) ∈ A ↔ T.param (T.coord x.val) = x.val
    exact ⟨fun hx => T.rightInvOn_coord hx, fun h => h ▸ T.bijOn_param.mapsTo x.property⟩
  have hClosed : IsClosed {x : U | x.val ∈ A} := by
    rw [he]
    exact isClosed_eq (continuousOn_iff_continuous_restrict.mp hF) continuous_subtype_val
  apply ((isLocallyClosed_tfae A).out 0 2).mpr
  intro x hx
  exact ⟨U, hU.mem_nhds (T.coord_mapsTo hx), hClosed⟩

end SmoothCellChart

end LeanOMIN
