import LeanOMIN.Chapter5.LineHardt

open Set Function

namespace LeanOMIN

private def scalarGraphMap {n : ℕ} (f : Rn n → ℝ) (x : Rn n) : Rn (1 + n) :=
  lineParameterEncoding n (f x, x)

private theorem scalarGraphMap_first {n : ℕ} (f : Rn n → ℝ) (x : Rn n) : scalarGraphMap f x 0 = f x :=
  lineParameterEncoding_first (f x, x)

private theorem scalarGraphMap_injective {n : ℕ} (f : Rn n → ℝ) : Injective (scalarGraphMap f) := by
  intro x y he
  have h := (lineParameterEncoding n).injective he
  exact congrArg Prod.snd h

private def scalarGraphHomeomorph (S : OMinStructure) {n : ℕ} {X : Set (Rn n)} {f : Rn n → ℝ}
    (hX : S.Definable X) (hf : S.DefinableMap X f) (hfc : ContinuousOn f X) :
    DefinableHomeomorph S X (scalarGraphMap f '' X) := by
  let E := S.lineParameterPairHomeomorph n
  let g := scalarGraphMap f
  let p := Prod.snd ∘ E.inverse
  have hLeft (x : Rn n) : p (g x) = x := congrArg Prod.snd (E.invOn.1 (mem_univ (f x, x)))
  have hId : S.DefinableMap X (id : Rn n → Rn n) :=
    S.definableMap_coordinateEmbedding (Embedding.refl _) hX
  have hDef : S.DefinableMap X g :=
    S.definable_comp (S.definableMap_prodMk hf hId) E.definable_forward (mapsTo_univ _ _)
  have hG := S.definable_image hDef
  have hP : S.DefinableMap (univ : Set (Rn (1 + n))) p :=
    S.definable_comp E.definable_inverse (S.definableMap_prod_snd ℝ (Rn n)) (mapsTo_univ _ _)
  have hpCont : Continuous p := continuous_snd.comp (continuousOn_univ.mp E.continuous_inverse)
  refine ⟨g, p, fun _ hx => mem_image_of_mem _ hx, ?_, ?_, hDef,
    S.definable_restrict (subset_univ _) hG hP,
    E.continuous_forward.comp (hfc.prodMk continuousOn_id) (mapsTo_univ _ _), hpCont.continuousOn⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hLeft]
  · refine ⟨fun x _ => hLeft x, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [hLeft]

private theorem coordinateFiber_scalarGraph {n : ℕ} (X : Set (Rn n)) (f : Rn n → ℝ) (c : ℝ) :
    coordinateFiber (scalarToRn1 c) (scalarGraphMap f '' X) = {x ∈ X | f x = c} := by
  ext x
  change Fin.append (scalarToRn1 c) x ∈ scalarGraphMap f '' X ↔ x ∈ X ∧ f x = c
  rw [← lineParameterEncoding_apply (c, x)]
  constructor
  · rintro ⟨y, hy, he⟩
    have he' : (f y, y) = (c, x) := (lineParameterEncoding n).injective he
    have hxy : y = x := congrArg Prod.snd he'
    subst y
    exact ⟨hy, congrArg Prod.fst he'⟩
  · rintro ⟨hx, hEq⟩
    refine ⟨x, hx, ?_⟩
    change lineParameterEncoding n (f x, x) = lineParameterEncoding n (c, x)
    rw [hEq]

/-- Hardt triviality for a continuous real-valued definable map, compatible
with a finite list of definable subsets of its domain. -/
theorem OMinStructure.exists_scalarMapHardtTrivialization (S : OMinStructure) {n : ℕ}
    {X : Set (Rn n)} (hX : S.Definable X) {f : Rn n → ℝ}
    (hf : S.DefinableMap X f) (hfc : ContinuousOn f X)
    (sets : List (Set (Rn n))) (hSets : ∀ Y ∈ sets, S.Definable Y ∧ Y ⊆ X) :
    ∃ P : Set (Set ℝ), IsDefinableLinePartition S univ P ∧ ∀ C ∈ P,
      ∃ c ∈ C, let F := {x ∈ X | f x = c}
        ∃ e : DefinableHomeomorph S (C ×ˢ F) {x ∈ X | f x ∈ C},
          (∀ p ∈ C ×ˢ F, f (e.forward p) = p.1) ∧
          ∀ Y ∈ sets, ∀ p ∈ C ×ˢ F, e.forward p ∈ Y ↔ p.2 ∈ Y := by
  let G := scalarGraphMap f '' X
  let E := scalarGraphHomeomorph S hX hf hfc
  let adapted := sets.map (fun Y => scalarGraphMap f '' Y)
  have hAdapted (Y : Set (Rn (1 + n))) (hY : Y ∈ adapted) : S.Definable Y := by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hY
    exact S.definable_image (S.definable_restrict (hSets A hA).2 (hSets A hA).1 E.definable_forward)
  obtain ⟨P, hP, hPieces⟩ := S.exists_lineHardtTrivialization E.definable_target adapted hAdapted
  refine ⟨P, hP, ?_⟩
  intro C hC
  obtain ⟨c, hc, e, hHeight, hMatch⟩ := hPieces C hC
  let F := {x ∈ X | f x = c}
  have hF : coordinateFiber (scalarToRn1 c) (scalarGraphMap f '' X) = F := coordinateFiber_scalarGraph X f c
  have hCD := hP.definable C hC
  have hFD : S.Definable F := S.definable_eq_of_definableMaps hf (S.definable_const X c hX)
  have hOriginal (p : ℝ × Rn n) (hp : p ∈ C ×ˢ F) : p ∈ C ×ˢ coordinateFiber (scalarToRn1 c) G :=
    ⟨hp.1, hF.symm ▸ hp.2⟩
  let e' : DefinableHomeomorph S (C ×ˢ F) (lineParameterRestriction G C) :=
    e.restrict hOriginal subset_rfl (S.definable_prod hCD hFD) e.definable_target (fun p hp =>
      ⟨fun _ => ⟨hp.1, hF ▸ hp.2⟩, fun _ => e.maps_forward hp⟩)
  let EI : DefinableHomeomorph S {x ∈ X | f x ∈ C} (lineParameterRestriction G C) :=
    E.restrict (fun _ hx => hx.1) (fun _ hx => hx.1) (S.definable_preimageOn hf hCD)
      (S.definable_lineParameterRestriction E.definable_target hCD) (fun x hx => by
        change (scalarGraphMap f x ∈ G ∧ scalarGraphMap f x 0 ∈ C) ↔ x ∈ X ∧ f x ∈ C
        rw [scalarGraphMap_first]
        exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨E.maps_forward hx, h.2⟩⟩)
  let U := e'.trans EI.symm
  have hGraph (p : ℝ × Rn n) (hp : p ∈ C ×ˢ F) : scalarGraphMap f (U.forward p) = e.forward p :=
    EI.invOn.2 (e'.maps_forward hp)
  have hMem (Y : Set (Rn n)) (x : Rn n) : scalarGraphMap f x ∈ scalarGraphMap f '' Y ↔ x ∈ Y := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact (scalarGraphMap_injective f he) ▸ hy
    · intro hx
      exact mem_image_of_mem _ hx
  refine ⟨c, hc, U, ?_, ?_⟩
  · intro p hp
    rw [← scalarGraphMap_first f (U.forward p), hGraph p hp]
    exact hHeight p (hOriginal p hp)
  · intro Y hY p hp
    have hpF : f p.2 = c := hp.2.2
    have hpGraph : Fin.append (scalarToRn1 c) p.2 = scalarGraphMap f p.2 := by
      rw [scalarGraphMap, hpF, lineParameterEncoding_apply]
    calc
      U.forward p ∈ Y ↔ scalarGraphMap f (U.forward p) ∈ scalarGraphMap f '' Y := (hMem _ _).symm
      _ ↔ e.forward p ∈ scalarGraphMap f '' Y := by rw [hGraph p hp]
      _ ↔ Fin.append (scalarToRn1 c) p.2 ∈ scalarGraphMap f '' Y :=
        hMatch _ (List.mem_map_of_mem hY) p (hOriginal p hp)
      _ ↔ p.2 ∈ Y := by rw [hpGraph, hMem]

end LeanOMIN
