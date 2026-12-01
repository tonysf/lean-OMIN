import LeanOMIN.Chapter4.ClosedBandEquivalence
import LeanOMIN.Chapter4.VerticalCoordinates
import LeanOMIN.Chapter5.FamilyFiberMaps

/-!
# Uniform comparison of closed vertical bands

The proportional-height relation determines a definable family of
comparisons even at collapsed intervals. The ordinary real band theorem
supplies continuity on each compact fiber.
-/

open Set Function

namespace LeanOMIN

/-- The parameter family of closed bands with fixed horizontal domain. -/
def familyClosedBand {m n : ℕ} (C : Set (Rn m)) (A : Set (Rn n))
    (l u : Rn m × Rn n → ℝ) : Set (Rn m × (Rn n × ℝ)) :=
  {q | q.1 ∈ C ∧ q.2.1 ∈ A ∧ q.2.2 ∈ Icc (l (q.1, q.2.1)) (u (q.1, q.2.1))}

private theorem definable_le_on {S : OMinStructure} {α : Type} [RnEncoding α]
    {D : Set α} {f g : α → ℝ} (hD : DefinableSetOf S.Definable D)
    (hf : S.DefinableMap D f) (hg : S.DefinableMap D g) :
    DefinableSetOf S.Definable {x ∈ D | f x ≤ g x} := by
  have h : {x ∈ D | f x ≤ g x} = D ∩ {x ∈ D | g x < f x}ᶜ := by
    ext x
    change (x ∈ D ∧ f x ≤ g x) ↔ x ∈ D ∧ ¬ (x ∈ D ∧ g x < f x)
    rw [← not_lt]
    tauto
  rw [h]
  exact S.definable_inter hD (S.definable_compl (S.definable_lt_of_definableMaps hg hf))

/-- Families of closed vertical bands are definable when their endpoint
functions are definable on the base. -/
theorem OMinStructure.definable_familyClosedBand (S : OMinStructure) {m n : ℕ}
    {C : Set (Rn m)} {A : Set (Rn n)} {l u : Rn m × Rn n → ℝ}
    (hC : S.Definable C) (hA : S.Definable A) (hl : S.DefinableMap (C ×ˢ A) l)
    (hu : S.DefinableMap (C ×ˢ A) u) : DefinableSetOf S.Definable (familyClosedBand C A l u) := by
  let P := Rn m × (Rn n × ℝ)
  let D : Set P := C ×ˢ (A ×ˢ univ)
  have hD : DefinableSetOf S.Definable D := S.definable_prod hC
    (S.definable_prod hA (show DefinableSetOf S.Definable (univ : Set ℝ) from S.definable_univ))
  have ht := S.definable_restrict (B := D) (subset_univ D) hD (S.definableMap_prod_fst (Rn m) (Rn n × ℝ))
  have hq := S.definable_restrict (B := D) (subset_univ D) hD (S.definableMap_prod_snd (Rn m) (Rn n × ℝ))
  have hx := S.definable_comp hq (S.definableMap_prod_fst (Rn n) ℝ) (mapsTo_univ _ _)
  have hr := S.definable_comp hq (S.definableMap_prod_snd (Rn n) ℝ) (mapsTo_univ _ _)
  have hl' := S.definable_comp (S.definableMap_prodMk ht hx) hl (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hu' := S.definable_comp (S.definableMap_prodMk ht hx) hu (fun q hq => ⟨hq.1, hq.2.1⟩)
  have h := S.definable_inter (definable_le_on hD hl' hr) (definable_le_on hD hr hu')
  have he : familyClosedBand C A l u =
      {q : P | q ∈ D ∧ l (q.1, q.2.1) ≤ q.2.2} ∩ {q : P | q ∈ D ∧ q.2.2 ≤ u (q.1, q.2.1)} := by
    ext q
    change (q.1 ∈ C ∧ q.2.1 ∈ A ∧ q.2.2 ∈ Icc _ _) ↔
      ((q.1 ∈ C ∧ q.2.1 ∈ A ∧ q.2.2 ∈ univ) ∧ _) ∧ (q.1 ∈ C ∧ q.2.1 ∈ A ∧ q.2.2 ∈ univ) ∧ _
    simp only [mem_Icc, mem_univ, and_true]
    tauto
  rw [he]
  exact h

private theorem bandEq_unique {l u l' u' s t : ℝ} (h : l = u ↔ l' = u')
    (hs : s ∈ Icc l' u') (ht : t ∈ Icc l' u')
    (hE : (u - l) * (s - l') = (u - l) * (t - l')) : s = t := by
  by_cases he : l = u
  · have he' := h.mp he
    exact (le_antisymm (he' ▸ hs.2) (he' ▸ hs.1)).trans
      (le_antisymm (he' ▸ ht.2) (he' ▸ ht.1)).symm
  · have hSub : s - l' = t - l' := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm he)) hE
    linarith

/-- The fiberwise proportional-height map of closed bands is definable in
the parameter even when some intervals collapse. Within each parameter
fiber it is a continuous bijection and maps both endpoints to their analogues. -/
theorem OMinStructure.exists_familyClosedBandChart (S : OMinStructure) [DefinableRealField S]
    {m n : ℕ} {C : Set (Rn m)} {A : Set (Rn n)} {l u l' u' : Rn m × Rn n → ℝ}
    (hC : S.Definable C) (hA : S.Definable A) (hCompact : IsCompact A)
    (hl : S.DefinableMap (C ×ˢ A) l) (hu : S.DefinableMap (C ×ˢ A) u)
    (hl' : S.DefinableMap (C ×ˢ A) l') (hu' : S.DefinableMap (C ×ˢ A) u')
    (hCont : ∀ t ∈ C, ContinuousOn (fun x => l (t, x)) A ∧ ContinuousOn (fun x => u (t, x)) A ∧
      ContinuousOn (fun x => l' (t, x)) A ∧ ContinuousOn (fun x => u' (t, x)) A)
    (hOrder : ∀ q ∈ C ×ˢ A, l q ≤ u q ∧ l' q ≤ u' q)
    (hCollapse : ∀ q ∈ C ×ˢ A, l q = u q ↔ l' q = u' q) :
    ∃ g : Rn m × (Rn n × ℝ) → Rn n × ℝ,
      S.DefinableMap (familyClosedBand C A l u) g ∧
      (∀ t ∈ C, ContinuousOn (fun p => g (t, p)) (closedVerticalBand A (fun x => l (t, x)) (fun x => u (t, x)))) ∧
      (∀ t ∈ C, BijOn (fun p => g (t, p))
        (closedVerticalBand A (fun x => l (t, x)) (fun x => u (t, x)))
        (closedVerticalBand A (fun x => l' (t, x)) (fun x => u' (t, x)))) ∧
      (∀ q ∈ familyClosedBand C A l u, (g q).1 = q.2.1) ∧
      ∀ q ∈ C ×ˢ A, g (q.1, (q.2, l q)) = (q.2, l' q) ∧ g (q.1, (q.2, u q)) = (q.2, u' q) := by
  let P := Rn m × (Rn n × ℝ)
  let D := familyClosedBand C A l u
  let E := familyClosedBand C A l' u'
  have hD := S.definable_familyClosedBand hC hA hl hu
  have hE := S.definable_familyClosedBand hC hA hl' hu'
  let W := D ×ˢ (univ : Set ℝ)
  have hW : DefinableSetOf S.Definable W := S.definable_prod hD
    (show DefinableSetOf S.Definable (univ : Set ℝ) from S.definable_univ)
  let basePoint (p : P × ℝ) := (p.1.1, p.1.2.1)
  let r (p : P × ℝ) := p.1.2.2
  let s (p : P × ℝ) := p.2
  have h1 := S.definable_restrict (B := W) (subset_univ W) hW (S.definableMap_prod_fst P ℝ)
  have hp := S.definable_comp h1 (S.definableMap_prod_fst (Rn m) (Rn n × ℝ)) (mapsTo_univ _ _)
  have h2 := S.definable_comp h1 (S.definableMap_prod_snd (Rn m) (Rn n × ℝ)) (mapsTo_univ _ _)
  have hx := S.definable_comp h2 (S.definableMap_prod_fst (Rn n) ℝ) (mapsTo_univ _ _)
  have hr := S.definable_comp h2 (S.definableMap_prod_snd (Rn n) ℝ) (mapsTo_univ _ _)
  have hs := S.definable_restrict (B := W) (subset_univ W) hW (S.definableMap_prod_snd P ℝ)
  have hBase : S.DefinableMap W basePoint := S.definableMap_prodMk hp hx
  have hMaps : MapsTo basePoint W (C ×ˢ A) := fun _ h => ⟨h.1.1, h.1.2.1⟩
  have hL := S.definable_comp hBase hl hMaps
  have hU := S.definable_comp hBase hu hMaps
  have hL' := S.definable_comp hBase hl' hMaps
  have hU' := S.definable_comp hBase hu' hMaps
  let R : Set (P × ℝ) := {p | p.1 ∈ D ∧ (p.1.1, (p.1.2.1, p.2)) ∈ E ∧
    (u (basePoint p) - l (basePoint p)) * (s p - l' (basePoint p)) =
      (u' (basePoint p) - l' (basePoint p)) * (r p - l (basePoint p))}
  have hR : DefinableSetOf S.Definable R := by
    have hBand := S.definable_preimageOn (S.definableMap_prodMk hp (S.definableMap_prodMk hx hs)) hE
    have hEquation := S.definable_eq_of_definableMaps
      (OMinStructure.definableMap_mul (OMinStructure.definableMap_sub hU hL) (OMinStructure.definableMap_sub hs hL'))
      (OMinStructure.definableMap_mul (OMinStructure.definableMap_sub hU' hL') (OMinStructure.definableMap_sub hr hL))
    have he : R = {p | p ∈ W ∧ (p.1.1, (p.1.2.1, p.2)) ∈ E} ∩
        {p | p ∈ W ∧ (u (basePoint p) - l (basePoint p)) * (s p - l' (basePoint p)) =
          (u' (basePoint p) - l' (basePoint p)) * (r p - l (basePoint p))} := by
      ext p
      change (_ ∧ _ ∧ _) ↔ ((_ ∧ p.2 ∈ univ) ∧ _) ∧ (_ ∧ p.2 ∈ univ) ∧ _
      simp only [mem_univ, and_true]
      tauto
    rw [he]
    exact S.definable_inter hBand hEquation
  have hLocal (t : Rn m) (ht : t ∈ C) : ∃ f : Rn n × ℝ → Rn n × ℝ,
      let M := closedVerticalBand A (fun x => l (t, x)) (fun x => u (t, x))
      let N := closedVerticalBand A (fun x => l' (t, x)) (fun x => u' (t, x))
      ContinuousOn f M ∧ BijOn f M N ∧ ∀ p ∈ M, (f p).1 = p.1 ∧ ((t, p), (f p).2) ∈ R := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hCont t ht
    obtain ⟨f, hfc, hfb, hGraph⟩ := exists_continuousOn_equiv_closedVerticalBands hCompact h₁ h₂ h₃ h₄
      (fun x hx => (hOrder (t, x) ⟨ht, hx⟩).1) (fun x hx => (hOrder (t, x) ⟨ht, hx⟩).2)
      (fun x hx => hCollapse (t, x) ⟨ht, hx⟩)
    refine ⟨f, hfc, hfb, fun p hp => ?_⟩
    have he : (p, f p) ∈ rawGraph _ f := ⟨hp, rfl⟩
    rw [hGraph] at he
    have hFirst : (f p).1 = p.1 := he.2.2.1.symm
    refine ⟨hFirst, ⟨ht, hp⟩, ⟨ht, hp.1, ?_⟩, ?_⟩
    · rw [← hFirst]
      exact he.2.1.2
    · change (u (t, p.1) - l (t, p.1)) * ((f p).2 - l' (t, p.1)) =
        (u' (t, p.1) - l' (t, p.1)) * (p.2 - l (t, p.1))
      rw [← hFirst]
      have h := he.2.2.2
      change (u (t, p.1) - l (t, p.1)) * ((f p).2 - l' (t, (f p).1)) =
        (u' (t, (f p).1) - l' (t, (f p).1)) * (p.2 - l (t, p.1)) at h
      rw [hFirst] at h ⊢
      exact h
  have hExists (q : P) (hq : q ∈ D) : ∃ y, (q, y) ∈ R := by
    obtain ⟨f, _, _, h⟩ := hLocal q.1 hq.1
    exact ⟨(f q.2).2, (h q.2 hq.2).2⟩
  obtain ⟨g, hg, hGr⟩ := S.definableChoiceOn hD hR hExists
  have hUnique (q : P) (hq : q ∈ D) {v w : ℝ} (hv : (q, v) ∈ R) (hw : (q, w) ∈ R) : v = w :=
    bandEq_unique (hCollapse (q.1, q.2.1) ⟨hq.1, hq.2.1⟩) hv.2.1.2.2 hw.2.1.2.2 (hv.2.2.trans hw.2.2.symm)
  let G (q : P) := (q.2.1, g q)
  have hG : S.DefinableMap D G := by
    have hpr := S.definable_restrict (B := D) (subset_univ D) hD (S.definableMap_prod_snd (Rn m) (Rn n × ℝ))
    exact S.definableMap_prodMk (S.definable_comp hpr (S.definableMap_prod_fst (Rn n) ℝ) (mapsTo_univ _ _)) hg
  have hFiber (t : Rn m) (ht : t ∈ C) : ∃ f : Rn n × ℝ → Rn n × ℝ,
      let M := closedVerticalBand A (fun x => l (t, x)) (fun x => u (t, x))
      let N := closedVerticalBand A (fun x => l' (t, x)) (fun x => u' (t, x))
      ContinuousOn f M ∧ BijOn f M N ∧ EqOn (fun p => G (t, p)) f M := by
    obtain ⟨f, hfc, hfb, he⟩ := hLocal t ht
    refine ⟨f, hfc, hfb, fun p hp => Prod.ext (he p hp).1.symm ?_⟩
    exact hUnique (t, p) ⟨ht, hp⟩ (hGr _ ⟨ht, hp⟩) (he p hp).2
  refine ⟨G, hG, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro t ht
    obtain ⟨f, hfc, _, he⟩ := hFiber t ht
    exact hfc.congr he
  · intro t ht
    obtain ⟨f, _, hfb, he⟩ := hFiber t ht
    exact hfb.congr he.symm
  · intro q hq
    have hLo : (q.1, (q.2, l q)) ∈ D := ⟨hq.1, hq.2, left_mem_Icc.mpr (hOrder q hq).1⟩
    have hHi : (q.1, (q.2, u q)) ∈ D := ⟨hq.1, hq.2, right_mem_Icc.mpr (hOrder q hq).1⟩
    refine ⟨Prod.ext rfl (hUnique _ hLo (hGr _ hLo) ?_), Prod.ext rfl (hUnique _ hHi (hGr _ hHi) ?_)⟩
    · refine ⟨hLo, ⟨hq.1, hq.2, left_mem_Icc.mpr (hOrder q hq).2⟩, ?_⟩
      simp only [basePoint, r, s, Prod.mk.eta, sub_self, mul_zero]
    · exact ⟨hHi, ⟨hq.1, hq.2, right_mem_Icc.mpr (hOrder q hq).2⟩, mul_comm _ _⟩

end LeanOMIN
