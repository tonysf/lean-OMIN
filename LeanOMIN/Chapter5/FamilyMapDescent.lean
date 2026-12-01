import LeanOMIN.Chapter5.FamilyMaps
import LeanOMIN.Chapter5.TypeGerms
import LeanOMIN.Ominimal.LinearAlgebra

/-!
# Descent of maps from a generic fiber

A definable graph on a generic fiber is an actual family of graphs
after restriction to a large definable set of parameters.
-/

open Set Filter Function

namespace LeanOMIN

namespace DefinableGerm

variable {S : OMinStructure} {m n k : ℕ} {l : Filter (Rn m)} [DecidesDefinable S l]

private theorem eventually_no_witness {W : Type} [RnEncoding W] [Zero W]
    {R : Set (Rn m × W)} (hR : DefinableSetOf S.Definable R)
    (hNone : ∀ (f : Rn m → W), S.DefinableMap univ f → ¬ ∀ᶠ t in l, (t, f t) ∈ R) :
    ∀ᶠ t in l, ∀ w, (t, w) ∉ R := by
  have hP : S.Definable {t : Rn m | ∃ w, (t, w) ∈ R} :=
    S.definable_existsLast (P := fun t w => (t, w) ∈ R) hR
  have hBad : ¬ ∀ᶠ t in l, ∃ w, (t, w) ∈ R := by
    intro hNear
    obtain ⟨f, hf, he⟩ := S.exists_definable_witness_eventually hR hNear
    exact hNone f hf he
  have hGood : ∀ᶠ t in l, ¬ ∃ w, (t, w) ∈ R :=
    (DecidesDefinable.compl_mem_iff hP).mpr hBad
  exact hGood.mono (fun _ h w hw => h ⟨w, hw⟩)

theorem eventually_mem_codomain_of_genericGraph
    {Γ : Set (Rn m × Rn (n + k))} {Y : Set (Rn m × Rn k)}
    (hΓ : DefinableSetOf S.Definable Γ) (hY : DefinableSetOf S.Definable Y)
    (hRange : ∀ (u : Fin n → DefinableGerm S l) (v : Fin k → DefinableGerm S l),
      Fin.append u v ∈ genericFiber S l Γ → v ∈ genericFiber S l Y) :
    ∀ᶠ t in l, ∀ u v, (t, Fin.append u v) ∈ Γ → (t, v) ∈ Y := by
  let W := Rn n × Rn k
  let Bad : Set (Rn m × W) := {p | (p.1, Fin.append p.2.1 p.2.2) ∈ Γ ∧ (p.1, p.2.2) ∉ Y}
  have ht := S.definableMap_prod_fst (Rn m) W
  have hw := S.definableMap_prod_snd (Rn m) W
  have hu := S.definable_comp hw (S.definableMap_prod_fst (Rn n) (Rn k)) (mapsTo_univ _ _)
  have hv := S.definable_comp hw (S.definableMap_prod_snd (Rn n) (Rn k)) (mapsTo_univ _ _)
  have hBad : DefinableSetOf S.Definable Bad := by
    have h₁ := S.definable_preimageOn (S.definableMap_prodMk ht (definableMap_append_encoded hu hv)) hΓ
    have h₂ := S.definable_preimageOn (S.definableMap_prodMk ht hv) (show DefinableSetOf S.Definable Yᶜ from
      S.definable_compl hY)
    simpa only [Bad, encodeSet, preimage_inter, ← setOf_and, mem_univ, true_and, mem_compl_iff] using
      S.definable_inter h₁ h₂
  have hNo : ∀ (f : Rn m → W), S.DefinableMap univ f → ¬ ∀ᶠ t in l, (t, f t) ∈ Bad := by
    intro f hf hNear
    have hU := S.definable_comp hf (S.definableMap_prod_fst (Rn n) (Rn k)) (mapsTo_univ _ _)
    have hV := S.definable_comp hf (S.definableMap_prod_snd (Rn n) (Rn k)) (mapsTo_univ _ _)
    have hGraph := (append_vectorOfFun_mem_genericFiber_iff (l := l) hU hV).mpr
      (hNear.mono fun _ h => h.1)
    have hYNear := (vectorOfFun_mem_genericFiber_iff hV).mp (hRange _ _ hGraph)
    letI : l.NeBot := DecidesDefinable.neBot (S := S)
    obtain ⟨t, htBad, htY⟩ := (hNear.and hYNear).exists
    exact htBad.2 htY
  filter_upwards [eventually_no_witness hBad hNo] with t ht u v h
  by_contra hn
  exact ht (u, v) ⟨h, hn⟩

theorem eventually_unique_of_genericGraph {Γ : Set (Rn m × Rn (n + k))}
    (hΓ : DefinableSetOf S.Definable Γ)
    (hUnique : ∀ (u : Fin n → DefinableGerm S l) (v w : Fin k → DefinableGerm S l),
      Fin.append u v ∈ genericFiber S l Γ → Fin.append u w ∈ genericFiber S l Γ → v = w) :
    ∀ᶠ t in l, ∀ u v w, (t, Fin.append u v) ∈ Γ → (t, Fin.append u w) ∈ Γ → v = w := by
  let W := Rn n × (Rn k × Rn k)
  let Q := Rn m × W
  let Bad : Set Q := {p | (p.1, Fin.append p.2.1 p.2.2.1) ∈ Γ ∧
    (p.1, Fin.append p.2.1 p.2.2.2) ∈ Γ ∧ p.2.2.1 ≠ p.2.2.2}
  have ht := S.definableMap_prod_fst (Rn m) W
  have hw := S.definableMap_prod_snd (Rn m) W
  have hu := S.definable_comp hw (S.definableMap_prod_fst (Rn n) (Rn k × Rn k)) (mapsTo_univ _ _)
  have hy := S.definable_comp hw (S.definableMap_prod_snd (Rn n) (Rn k × Rn k)) (mapsTo_univ _ _)
  have hv := S.definable_comp hy (S.definableMap_prod_fst (Rn k) (Rn k)) (mapsTo_univ _ _)
  have hz := S.definable_comp hy (S.definableMap_prod_snd (Rn k) (Rn k)) (mapsTo_univ _ _)
  have hU : DefinableSetOf S.Definable (univ : Set Q) := by
    change S.Definable (encodeSet _ _)
    rw [encodeSet, preimage_univ]
    exact S.definable_univ
  have hEq : DefinableSetOf S.Definable {p : Q | p.2.2.1 = p.2.2.2} := by
    simpa only [mem_univ, true_and, dist_eq_zero] using
      S.definable_eq_of_definableMaps (S.definableMap_dist hv hz) (S.definable_const _ (0 : ℝ) hU)
  have hBad : DefinableSetOf S.Definable Bad := by
    have h₁ := S.definable_preimageOn (S.definableMap_prodMk ht (definableMap_append_encoded hu hv)) hΓ
    have h₂ := S.definable_preimageOn (S.definableMap_prodMk ht (definableMap_append_encoded hu hz)) hΓ
    simpa only [Bad, encodeSet, preimage_inter, preimage_compl, ← setOf_and, mem_univ, true_and,
      mem_compl_iff, mem_setOf_eq] using S.definable_inter h₁ (S.definable_inter h₂ (S.definable_compl hEq))
  have hNo : ∀ (f : Rn m → W), S.DefinableMap univ f → ¬ ∀ᶠ t in l, (t, f t) ∈ Bad := by
    intro f hf hNear
    have hU' := S.definable_comp hf (S.definableMap_prod_fst (Rn n) (Rn k × Rn k)) (mapsTo_univ _ _)
    have hY := S.definable_comp hf (S.definableMap_prod_snd (Rn n) (Rn k × Rn k)) (mapsTo_univ _ _)
    have hV := S.definable_comp hY (S.definableMap_prod_fst (Rn k) (Rn k)) (mapsTo_univ _ _)
    have hZ := S.definable_comp hY (S.definableMap_prod_snd (Rn k) (Rn k)) (mapsTo_univ _ _)
    have h₁ := (append_vectorOfFun_mem_genericFiber_iff (l := l) hU' hV).mpr
      (hNear.mono fun _ h => h.1)
    have h₂ := (append_vectorOfFun_mem_genericFiber_iff (l := l) hU' hZ).mpr
      (hNear.mono fun _ h => h.2.1)
    have hEqNear := vectorOfFun_eq_iff.mp (hUnique _ _ _ h₁ h₂)
    letI : l.NeBot := DecidesDefinable.neBot (S := S)
    obtain ⟨t, htBad, htEq⟩ := (hNear.and hEqNear).exists
    exact htBad.2.2 htEq
  filter_upwards [eventually_no_witness hBad hNo] with t ht u v w h h'
  by_contra hn
  exact ht (u, v, w) ⟨h, h', hn⟩

end DefinableGerm

/-- Restriction of a definable family to a set of parameters. -/
def restrictFamily {m n : ℕ} (X : Set (Rn m × Rn n)) (A : Set (Rn m)) : Set (Rn m × Rn n) :=
  {p | p.1 ∈ A ∧ p ∈ X}

theorem definable_restrictFamily {S : OMinStructure} {m n : ℕ}
    {X : Set (Rn m × Rn n)} {A : Set (Rn m)}
    (hX : DefinableSetOf S.Definable X) (hA : S.Definable A) :
    DefinableSetOf S.Definable (restrictFamily X A) := by
  have h := S.definable_preimageOn (S.definableMap_prod_fst (Rn m) (Rn n)) hA
  have h' : DefinableSetOf S.Definable {p : Rn m × Rn n | p.1 ∈ A} := by
    simpa only [mem_univ, true_and] using h
  exact S.definable_inter h' hX

namespace DefinableType

open DefinableGerm

variable {S : OMinStructure} {m n k : ℕ}

/-- Coste 5.13. Every definable graph on a generic fiber comes from a
definable family of maps on a large definable parameter set. -/
theorem exists_familyMap_of_genericGraph (p : DefinableType S m)
    {Γ : Set (Rn m × Rn (n + k))} {X : Set (Rn m × Rn n)} {Y : Set (Rn m × Rn k)}
    (hΓ : DefinableSetOf S.Definable Γ) (hX : DefinableSetOf S.Definable X)
    (hY : DefinableSetOf S.Definable Y)
    (hDom : ∀ u, u ∈ p.fiber X ↔ ∃ v, Fin.append u v ∈ p.fiber Γ)
    (hRange : ∀ u v, Fin.append u v ∈ p.fiber Γ → v ∈ p.fiber Y)
    (hUnique : ∀ u v w, Fin.append u v ∈ p.fiber Γ → Fin.append u w ∈ p.fiber Γ → v = w) :
    ∃ A, p.large A ∧ ∃ f : DefinableFamilyMap S (restrictFamily X A) (restrictFamily Y A),
      p.fiber f.graph = p.fiber Γ := by
  have hEq : p.fiber (genericFiberPrefix Γ) = p.fiber X := by
    ext u
    exact (mem_genericFiberPrefix_iff hΓ u).trans (hDom u).symm
  have hD := (genericFiber_eq_iff_eventually (definable_genericFiberPrefix hΓ) hX).mp hEq
  have hR := eventually_mem_codomain_of_genericGraph hΓ hY hRange
  have hU := eventually_unique_of_genericGraph hΓ hUnique
  obtain ⟨A, hA, hLarge⟩ := p.mem_toFilter_iff.mp (hD.and (hR.and hU))
  have hADef := p.large_definable hA
  have hXA := definable_restrictFamily hX hADef
  have hΓR := definable_graphRelation hΓ
  have hExists (q : Rn m × Rn n) (hq : q ∈ restrictFamily X A) :
      ∃ v, (q, v) ∈ graphRelation Γ := ((hLarge hq.1).1 q.2).mpr hq.2
  obtain ⟨f, hf, hF⟩ := S.definableChoiceOn hXA hΓR hExists
  let F : DefinableFamilyMap S (restrictFamily X A) (restrictFamily Y A) :=
    ⟨f, hXA, hf, fun q hq => ⟨hq.1, (hLarge hq.1).2.1 q.2 (f q) (hF q hq)⟩⟩
  refine ⟨A, hA, F, (genericFiber_eq_iff_eventually F.definable_graph hΓ).mpr ?_⟩
  have hNear : ∀ᶠ t in p.toFilter, t ∈ A := (p.mem_toFilter_iff_of_definable hADef).mpr hA
  filter_upwards [hNear] with t ht v
  obtain ⟨⟨u, w⟩, rfl⟩ := (splitAtEquiv n k).symm.surjective v
  rw [splitAtEquiv_symm_apply, F.mem_graph_append_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hU, rfl⟩
    exact hF (t, u) hU
  · intro hIn
    have hu : (t, u) ∈ X := ((hLarge ht).1 u).mp ⟨w, hIn⟩
    have hDom' : (t, u) ∈ restrictFamily X A := ⟨ht, hu⟩
    exact ⟨hDom', (hLarge ht).2.2 u w (f (t, u)) hIn (hF (t, u) hDom')⟩

end DefinableType

end LeanOMIN
