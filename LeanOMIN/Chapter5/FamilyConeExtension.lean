import LeanOMIN.Chapter4.TriangulationCorrection
import LeanOMIN.Chapter5.FamilyFiberMaps

/-!
# Families of radial cone extensions

Boundary maps on a fixed compact cone extend radially within each fiber.
A single definable choice of ray coordinates makes the extension definable
as a family.
-/

open Set Function

namespace LeanOMIN

/-- Family form of the fixed-model radial extension. Both the domain and
range of each boundary map are the same fixed base of the cone. -/
theorem OMinStructure.exists_familyConeExtension (S : OMinStructure) {m n : ℕ}
    {C : Set (Rn m)} {B : Set (Rn n)} {a : Rn n} {f : Rn m × Rn n → Rn n}
    (hC : S.Definable C) (hB : S.Definable B) (hCompact : IsCompact B) (ha : a ∉ B)
    (hRays : HasUniqueRays a B) (hf : S.DefinableMap (C ×ˢ B) f)
    (hCont : ∀ t ∈ C, ContinuousOn (fun u => f (t, u)) B)
    (hBij : ∀ t ∈ C, BijOn (fun u => f (t, u)) B B) :
    ∃ η : Rn m × Rn n → Rn n, S.DefinableMap (C ×ˢ coneOver a B) η ∧
      (∀ t ∈ C, ContinuousOn (fun u => η (t, u)) (coneOver a B)) ∧
      (∀ t ∈ C, BijOn (fun u => η (t, u)) (coneOver a B) (coneOver a B)) ∧
      EqOn η f (C ×ˢ B) ∧
      ∀ t ∈ C, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, η (t, conePoint a r x) = conePoint a r (f (t, x)) := by
  let Q := coneOver a B
  let W := Icc (0 : ℝ) 1 ×ˢ B
  have hW : DefinableSetOf S.Definable W := S.definable_prod (S.definableIcc 0 1) hB
  have hWfst := S.definable_restrict (B := W) (subset_univ W) hW (S.definableMap_prod_fst ℝ (Rn n))
  have hWsnd := S.definable_restrict (B := W) (subset_univ W) hW (S.definableMap_prod_snd ℝ (Rn n))
  let c (p : ℝ × Rn n) := conePoint a p.1 p.2
  have hc : S.DefinableMap W c := S.definableMap_conePoint a hW hWfst hWsnd
  have hQ : S.Definable Q := S.definable_image hc
  let R : Set (Rn n × (ℝ × Rn n)) := {p | p.2 ∈ W ∧ p.1 = c p.2}
  have hR : DefinableSetOf S.Definable R := by
    have hSwap := S.definableMap_prodMk (S.definableMap_prod_snd (Rn n) (ℝ × Rn n))
      (S.definableMap_prod_fst (Rn n) (ℝ × Rn n))
    simpa only [R, rawGraph, mem_univ, true_and] using
      S.definable_preimageOn hSwap (show DefinableSetOf S.Definable (rawGraph W c) from hc)
  have hExists (z : Rn n) (hz : z ∈ Q) : ∃ y, (z, y) ∈ R := by
    obtain ⟨w, hw, he⟩ := hz
    exact ⟨w, hw, he.symm⟩
  obtain ⟨ψ, hψ, hRep⟩ := S.definableChoiceOn (show DefinableSetOf S.Definable Q from hQ) hR hExists
  let A := C ×ˢ Q
  have hA : DefinableSetOf S.Definable A := S.definable_prod hC hQ
  have hFirst := S.definable_restrict (B := A) (subset_univ A) hA (S.definableMap_prod_fst (Rn m) (Rn n))
  have hSecond := S.definable_restrict (B := A) (subset_univ A) hA (S.definableMap_prod_snd (Rn m) (Rn n))
  have hP := S.definable_comp hSecond hψ (fun _ h => h.2)
  have hRho := S.definable_comp hP hWfst (fun _ h => (hRep _ h.2).1)
  have hx := S.definable_comp hP hWsnd (fun _ h => (hRep _ h.2).1)
  have hF := S.definable_comp (S.definableMap_prodMk hFirst hx) hf (fun q hq => ⟨hq.1, (hRep q.2 hq.2).1.2⟩)
  let η (q : Rn m × Rn n) := conePoint a (ψ q.2).1 (f (q.1, (ψ q.2).2))
  have hη : S.DefinableMap A η := S.definableMap_conePoint a hA hRho hF
  have hCompare (t : Rn m) (ht : t ∈ C) : ∃ g : Rn n → Rn n,
      ContinuousOn g Q ∧ BijOn g Q Q ∧ EqOn g (fun x => f (t, x)) B ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, g (conePoint a r x) = conePoint a r (f (t, x))) ∧
      EqOn (fun u => η (t, u)) g Q := by
    have hP := S.definableMap_prodMk (S.definable_const B t hB)
      (S.definableMap_coordinateEmbedding (Embedding.refl _) hB)
    have hG := S.definable_comp hP hf (fun _ hx => ⟨ht, hx⟩)
    obtain ⟨g, _, hgc, hgb, hge, hgr⟩ :=
      S.exists_definable_coneExtension hB hCompact ha hG (hCont t ht) (hBij t ht) hRays
    refine ⟨g, hgc, hgb, hge, hgr, fun z hz => ?_⟩
    have he := (hRep z hz).2
    change z = conePoint a (ψ z).1 (ψ z).2 at he
    change conePoint a (ψ z).1 (f (t, (ψ z).2)) = g z
    exact (hgr (ψ z).1 (hRep z hz).1.1 (ψ z).2 (hRep z hz).1.2).symm.trans (congrArg g he.symm)
  refine ⟨η, hη, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨g, hgc, _, _, _, he⟩ := hCompare t ht
    exact hgc.congr he
  · intro t ht
    obtain ⟨g, _, hgb, _, _, he⟩ := hCompare t ht
    exact hgb.congr he.symm
  · intro q hq
    obtain ⟨g, _, _, hg, _, he⟩ := hCompare q.1 hq.1
    have hMem : q.2 ∈ Q := ⟨(1, q.2), ⟨⟨zero_le_one, le_rfl⟩, hq.2⟩, conePoint_one _ _⟩
    exact (he hMem).trans (hg hq.2)
  · intro t ht r hr x hx
    obtain ⟨g, _, _, _, hg, he⟩ := hCompare t ht
    exact (he ⟨(r, x), ⟨hr, hx⟩, rfl⟩).trans (hg r hr x hx)

end LeanOMIN
