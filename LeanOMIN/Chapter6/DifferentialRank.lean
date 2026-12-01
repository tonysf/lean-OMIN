import LeanOMIN.Chapter6.DefinableSard
import LeanOMIN.Chapter6.DefinableTangents

open Set Function

namespace LeanOMIN

private def vectorFamily {q n : ℕ} (a : Rn (q * n)) (i : Fin q) : Rn n :=
  fun j => a (finProdFinEquiv (i, j))

private theorem vectorFamily_surjective (q n : ℕ) :
    Surjective (vectorFamily : Rn (q * n) → Fin q → Rn n) := by
  intro v
  refine ⟨fun k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_⟩
  funext i j
  simp only [vectorFamily, Equiv.symm_apply_apply]

private theorem finrank_range_ge_iff_exists_vectorFamily {n m q : ℕ} (L : Rn n →ₗ[ℝ] Rn m) :
    q ≤ Module.finrank ℝ L.range ↔
      ∃ a : Rn (q * n), LinearIndependent ℝ (fun i => L (vectorFamily a i)) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
    have hPre (i : Fin q) : ∃ w, L w = (v i : Rn m) := (v i).property
    choose w hw using hPre
    obtain ⟨a, ha⟩ := vectorFamily_surjective q n w
    refine ⟨a, ?_⟩
    have he : (fun i => L (vectorFamily a i)) = L.range.subtype ∘ v := by
      rw [ha]
      exact funext hw
    rw [he]
    exact hv.map' L.range.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · rintro ⟨a, ha⟩
    let v (i : Fin q) : L.range := ⟨L (vectorFamily a i), ⟨vectorFamily a i, rfl⟩⟩
    have hv : LinearIndependent ℝ v := ha.of_comp L.range.subtype
    simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

namespace OMinStructure

/-- For a definable map differentiable on an open domain, the locus where
its differential has rank at least a given integer is definable. -/
theorem definable_fderiv_finrank_ge (S : OMinStructure) {n m : ℕ} (q : ℕ)
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hOpen : IsOpen A) (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    S.Definable {x ∈ A | q ≤ Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range} := by
  let X := Rn n × Rn (q * n)
  let Y := A ×ˢ (univ : Set (Rn (q * n)))
  let D := Y ×ˢ (univ : Set (Rn q))
  let sumV (p : X × Rn q) : Rn m :=
    ∑ i, p.2 i • fderiv ℝ f p.1.1 (vectorFamily p.1.2 i)
  let B := {p ∈ D | p.2 ≠ 0 ∧ sumV p = 0}
  have hY : DefinableSetOf S.Definable Y := S.definable_prod hA S.definable_univ
  have hD : DefinableSetOf S.Definable D := S.definable_prod hY S.definable_univ
  have hx : S.DefinableMap D (fun p => p.1.1) :=
    S.definableMap_coordinateEmbedding ((Fin.castAddEmb (q * n)).trans (Fin.castAddEmb q)) hD
  have hCoeff : S.DefinableMap D Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb (n + q * n)) hD
  have hTuple (i : Fin q) : S.DefinableMap D (fun p => vectorFamily p.1.2 i) := by
    let e : Fin n ↪ Fin (q * n) :=
      ⟨fun j => finProdFinEquiv (i, j), fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
    exact S.definableMap_coordinateEmbedding
      (e.trans ((Fin.natAddEmb n).trans (Fin.castAddEmb q))) hD
  have hEval (i : Fin q) : S.DefinableMap D (fun p => fderiv ℝ f p.1.1 (vectorFamily p.1.2 i)) :=
    S.definable_comp (S.definableMap_prodMk hx (hTuple i))
      (S.definableMap_fderiv_apply_of_isOpen hA hOpen hf hDiff) (fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have hSum : S.DefinableMap D sumV := by
    apply OMinStructure.definableMap_of_coordinateRn hD
    intro j
    simpa only [sumV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (definableMap_finset_sum hD (Finset.univ : Finset (Fin q)) fun i _ =>
        definableMap_mul (S.definableMap_coordinate hCoeff i) (S.definableMap_coordinate (hEval i) j))
  have hCoeffZero := S.definable_preimageOn hCoeff (S.definable_singleton (0 : Rn q))
  have hSumZero := S.definable_preimageOn hSum (S.definable_singleton (0 : Rn m))
  have hB : DefinableSetOf S.Definable B := by
    change S.Definable (encodeSet (X × Rn q) B)
    convert S.definable_inter hD (S.definable_inter (S.definable_compl hCoeffZero) hSumZero) using 1
    ext z
    let p := (RnEncoding.equiv (α := X × Rn q)).symm z
    change (p ∈ D ∧ p.2 ≠ 0 ∧ sumV p = 0) ↔
      p ∈ D ∧ ¬(p ∈ D ∧ p.2 = 0) ∧ (p ∈ D ∧ sumV p = 0)
    tauto
  let dependent : Set X := {p | ∃ c : Rn q, (p, c) ∈ B}
  have hDependent : DefinableSetOf S.Definable dependent :=
    S.definable_existsLast (P := fun p c => (p, c) ∈ B) hB
  have hDependentIff (x : Rn n) (hxA : x ∈ A) (a : Rn (q * n)) :
      (x, a) ∈ dependent ↔ ¬ LinearIndependent ℝ (fun i => fderiv ℝ f x (vectorFamily a i)) := by
    rw [Fintype.not_linearIndependent_iff]
    constructor
    · rintro ⟨c, _, hNe, he⟩
      refine ⟨c, he, ?_⟩
      by_contra hn
      exact hNe (funext fun i => not_not.mp fun hi => hn ⟨i, hi⟩)
    · rintro ⟨c, he, i, hi⟩
      exact ⟨c, ⟨⟨hxA, mem_univ _⟩, mem_univ _⟩, fun h => hi (congrFun h i), he⟩
  let independent := Y \ dependent
  have hIndependent : DefinableSetOf S.Definable independent :=
    S.definable_inter hY (S.definable_compl hDependent)
  have hRank := S.definable_existsLast (P := fun x a => (x, a) ∈ independent) hIndependent
  convert hRank using 1
  ext x
  change (x ∈ A ∧ q ≤ Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range) ↔ _
  rw [finrank_range_ge_iff_exists_vectorFamily]
  constructor
  · rintro ⟨hxA, a, ha⟩
    exact ⟨a, ⟨hxA, mem_univ _⟩, fun h => (hDependentIff x hxA a).mp h ha⟩
  · rintro ⟨a, ⟨hxA, _⟩, ha⟩
    exact ⟨hxA, a, not_not.mp (fun h => ha ((hDependentIff x hxA a).mpr h))⟩

/-- Rank at most a given integer is a definable restriction of the source. -/
theorem definable_fderiv_finrank_le (S : OMinStructure) {n m : ℕ} (r : ℕ)
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hOpen : IsOpen A) (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    S.Definable {x ∈ A | Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range ≤ r} := by
  have hHigh := S.definable_fderiv_finrank_ge (r + 1) hA hf hOpen hDiff
  convert S.definable_inter hA (S.definable_compl hHigh) using 1
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  exact and_congr_right (fun hx => by simp only [hx, true_and, Nat.not_le, Nat.lt_succ_iff])

end OMinStructure

/-- Points of a source where the differential fails to be surjective. -/
def fderivCriticalSet {n m : ℕ} (A : Set (Rn n)) (f : Rn n → Rn m) : Set (Rn n) :=
  {x ∈ A | ¬ Surjective (fderiv ℝ f x)}

private theorem not_surjective_iff_finrank_range_lt {n m : ℕ} (L : Rn n →L[ℝ] Rn m) :
    ¬ Surjective L ↔ Module.finrank ℝ L.toLinearMap.range < m := by
  have hLe : Module.finrank ℝ L.toLinearMap.range ≤ m := by
    simpa only [Module.finrank_fin_fun] using L.toLinearMap.range.finrank_le
  have hEq : Module.finrank ℝ L.toLinearMap.range = m ↔ Surjective L := by
    change _ ↔ Surjective L.toLinearMap
    rw [← LinearMap.range_eq_top]
    constructor
    · intro he
      exact Submodule.eq_top_of_finrank_eq (he.trans (Module.finrank_fin_fun ℝ).symm)
    · intro he
      rw [he, finrank_top, Module.finrank_fin_fun]
  exact (not_congr hEq).symm.trans (lt_iff_le_and_ne.trans (and_iff_right hLe)).symm

namespace OMinStructure

theorem definable_fderivCriticalSet (S : OMinStructure) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hOpen : IsOpen A) (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    S.Definable (fderivCriticalSet A f) := by
  have hGe := S.definable_fderiv_finrank_ge m hA hf hOpen hDiff
  convert S.definable_inter hA (S.definable_compl hGe) using 1
  ext x
  change (x ∈ A ∧ ¬ Surjective (fderiv ℝ f x)) ↔ x ∈ A ∧
    ¬(x ∈ A ∧ m ≤ Module.finrank ℝ (fderiv ℝ f x).toLinearMap.range)
  exact and_congr_right (fun hx => by simp only [hx, true_and, not_le, not_surjective_iff_finrank_range_lt])

/-- Definable Sard. The critical values of a definable differentiable map
on an open definable domain have dimension strictly below the target dimension. -/
theorem dim_image_fderivCriticalSet_lt (S : OMinStructure) {n m : ℕ}
    {A : Set (Rn n)} {f : Rn n → Rn m} (hA : S.Definable A) (hf : S.DefinableMap A f)
    (hOpen : IsOpen A) (hDiff : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    S.dim (f '' fderivCriticalSet A f) < (m : WithBot ℕ) := by
  let C := fderivCriticalSet A f
  change S.dim (f '' C) < (m : WithBot ℕ)
  have hC := S.definable_fderivCriticalSet hA hf hOpen hDiff
  rcases C.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, image_empty, S.dim_eq_bot_iff.mpr rfl]
    exact WithBot.bot_lt_coe _
  · have hCSub : C ⊆ A := fun _ hx => hx.1
    obtain ⟨x, hx, hr⟩ := S.exists_dim_image_le_fderiv_finrank hC (S.definable_restrict hCSub hC hf)
      (fun x hx => hDiff x (hCSub hx)) hNe
    exact hr.trans_lt (WithBot.coe_lt_coe.mpr ((not_surjective_iff_finrank_range_lt _).mp hx.2))

end OMinStructure

end LeanOMIN
