import LeanOMIN.Chapter6.DefinableSmoothManifold
import LeanOMIN.Chapter6.SmoothTubularRadius
import LeanOMIN.Chapter6.MaximalSmoothLocus

open Set Function

namespace LeanOMIN

private theorem definableMap_pairAdd (S : OMinStructure) {n : ℕ} {U : Set (Rn n × Rn n)}
    (hU : DefinableSetOf S.Definable U) :
    S.DefinableMap U (fun p => p.1 + p.2) := by
  have hFirst : S.DefinableMap U Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hU
  have hSecond : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hU
  apply OMinStructure.definableMap_of_coordinateRn hU
  exact fun i => OMinStructure.definableMap_add (S.definableMap_coordinate hFirst i)
    (S.definableMap_coordinate hSecond i)

private theorem definableMap_invFunOn_pairAdd (S : OMinStructure) {n : ℕ} {U : Set (Rn n × Rn n)}
    (hU : DefinableSetOf S.Definable U)
    (hInj : InjOn (fun p : Rn n × Rn n => p.1 + p.2) U) :
    S.DefinableMap ((fun p : Rn n × Rn n => p.1 + p.2) '' U)
      (invFunOn (fun p : Rn n × Rn n => p.1 + p.2) U) := by
  let add := fun p : Rn n × Rn n => p.1 + p.2
  let graph := fun p : Rn n × Rn n => (add p, p)
  let g := invFunOn add U
  have hFirst : S.DefinableMap U Prod.fst := S.definableMap_coordinateEmbedding (Fin.castAddEmb n) hU
  have hSecond : S.DefinableMap U Prod.snd := S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hU
  have hId : S.DefinableMap U id := S.definableMap_prodMk hFirst hSecond
  have hGraph : DefinableSetOf S.Definable (graph '' U) :=
    S.definable_image (S.definableMap_prodMk (definableMap_pairAdd S hU) hId)
  have he : rawGraph (add '' U) g = graph '' U := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, he⟩, hEq⟩
      refine ⟨q, hq, Prod.ext he ?_⟩
      change p.2 = g p.1 at hEq
      rw [hEq, ← he]
      exact (hInj.leftInvOn_invFunOn hq).symm
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_image_of_mem add hq, (hInj.leftInvOn_invFunOn hq).symm⟩
  change DefinableSetOf S.Definable (rawGraph (add '' U) g)
  rwa [he]

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

private theorem exists_injOn_normalAddition_ball (hM : IsDefinableSmoothManifold S k d A)
    (hk : 1 < k) {x : Rn n} (hx : x ∈ A) :
    ∃ ε > 0, InjOn (fun p : Rn n × Rn n => p.1 + p.2)
      (manifoldNormalBundle A ∩ Metric.ball (x, 0) ε) := by
  obtain ⟨U, hxU, hU, ⟨T⟩⟩ := hM.local_chart x hx
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨ε, hε, hInj⟩ := T.exists_injOn_normalAddition_ball hk ⟨hx, hxU⟩
  refine ⟨min r ε, lt_min hr hε, hInj.mono ?_⟩
  intro p hp
  have hP₁ : p.1 ∈ U := by
    apply hBall
    have h := Metric.mem_ball.mp hp.2
    rw [Prod.dist_eq] at h
    exact ((le_max_left _ _).trans_lt h).trans_le (min_le_left _ _)
  refine ⟨?_, Metric.ball_subset_ball (min_le_right _ _) hp.2⟩
  rw [← T.manifoldNormalBundle_inter_eq (by omega) hU]
  exact ⟨hp.1, hP₁, mem_univ _⟩

/-- Local normal coordinates around each carrier point give a single
definable open tubular neighborhood with a smooth inverse. -/
theorem exists_definable_tubularNeighborhood (hM : IsDefinableSmoothManifold S k d A)
    {r : ℕ} (hrPos : 0 < r) (hr : r + 1 ≤ k) :
    ∃ W : Set (Rn n × Rn n), DefinableSetOf S.Definable W ∧ IsOpen W ∧
      (∀ x ∈ A, (x, 0) ∈ manifoldNormalBundle A ∩ W) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ r g Ω ∧
          MapsTo g Ω (manifoldNormalBundle A ∩ W) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalBundle A ∩ W) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalBundle A ∩ W) Ω := by
  let B := manifoldNormalBundle A
  let add := fun p : Rn n × Rn n => p.1 + p.2
  have hB := S.definable_manifoldNormalBundle hM.definable_carrier
  have hk : 1 < k := by omega
  have hBZero (x : Rn n) (hx : x ∈ A) : (x, 0) ∈ B := ⟨hx, fun _ _ => by simp⟩
  obtain ⟨W, hW, hWOpen, hZero, hInj⟩ :=
    S.exists_definable_open_normalAddition_injOn hB hBZero
      (fun _ hx => hM.exists_injOn_normalAddition_ball hk hx)
  let U := B ∩ W
  let Y := add '' U
  let g := invFunOn add U
  have hU : DefinableSetOf S.Definable U := S.definable_inter hB hW
  have hY : S.Definable Y := S.definable_image (definableMap_pairAdd S hU)
  have hg : S.DefinableMap Y g := definableMap_invFunOn_pairAdd S hU hInj
  have hInv : InvOn g add U Y := hInj.bijOn_image.invOn_invFunOn
  have hgMap : MapsTo g Y U := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hInv.1 hp]
  have hLocal (x : Rn n) (hx : x ∈ A) :
      ∃ V : Set (Rn n), x ∈ V ∧ IsOpen V ∧ V ⊆ Y ∧ ContDiffOn ℝ r g V := by
    obtain ⟨O, hxO, hOOpen, ⟨T⟩⟩ := hM.local_chart x hx
    obtain ⟨P, _, _, hPZero, X, _, hXOpen, hAX, q, _, hqDiff, hqMaps, _, hqInv⟩ :=
      T.exists_definable_tubularNeighborhood hrPos hr
    have hTB : T.normalBundle ⊆ B := by
      rw [← T.manifoldNormalBundle_inter_eq (by omega) hOOpen]
      exact inter_subset_left
    let V := X ∩ q ⁻¹' W
    have hVOpen : IsOpen V := hqDiff.continuousOn.isOpen_inter_preimage hXOpen hWOpen
    have hxCore : x ∈ A ∩ O := ⟨hx, hxO⟩
    have hxX : x ∈ X := hAX hxCore
    have hxQ := hqInv.1 (hPZero x hxCore)
    change q (x + 0) = (x, 0) at hxQ
    rw [add_zero] at hxQ
    have hxV : x ∈ V := ⟨hxX, by change q x ∈ W; rw [hxQ]; exact (hZero x hx).2⟩
    have hQMap : MapsTo q V U := fun _ hy => ⟨hTB (hqMaps hy.1).1, hy.2⟩
    have hVSub : V ⊆ Y := fun y hy => ⟨q y, hQMap hy, hqInv.2 hy.1⟩
    have hGAgree : EqOn g q V := by
      intro y hy
      have he := hInv.1 (hQMap hy)
      have hAdd : add (q y) = y := hqInv.2 hy.1
      rwa [hAdd] at he
    exact ⟨V, hxV, hVOpen, hVSub, (hqDiff.mono inter_subset_left).congr hGAgree⟩
  let Y₀ := interior Y
  have hY₀ : S.Definable Y₀ := S.definableInterior hY
  obtain ⟨Ω, hΩSub, hΩDef, hΩOpen, hgDiff, hMax⟩ :=
    S.exists_maximal_open_contDiffOn_pair r hY₀ isOpen_interior
      (S.definable_restrict interior_subset hY₀ hg)
  have hAΩ : A ⊆ Ω := by
    intro x hx
    obtain ⟨V, hxV, hVO, hV, hVDiff⟩ := hLocal x hx
    exact hMax V (interior_maximal hV hVO) hVO hVDiff hxV
  have hΩY : Ω ⊆ Y := hΩSub.trans interior_subset
  let W' := W ∩ add ⁻¹' Ω
  have hAddDef : S.DefinableMap (univ : Set (Rn n × Rn n)) add :=
    definableMap_pairAdd S S.definable_univ
  have hPre : DefinableSetOf S.Definable (add ⁻¹' Ω) := by
    simpa only [mem_univ, true_and] using S.definable_preimageOn hAddDef hΩDef
  have hW'Def : DefinableSetOf S.Definable W' := S.definable_inter hW hPre
  have hW'Open : IsOpen W' := hWOpen.inter (hΩOpen.preimage (continuous_fst.add continuous_snd))
  have hZero' (x : Rn n) (hx : x ∈ A) : (x, 0) ∈ B ∩ W' := by
    refine ⟨(hZero x hx).1, (hZero x hx).2, ?_⟩
    change add (x, 0) ∈ Ω
    simpa only [add, add_zero] using hAΩ hx
  have hSub : B ∩ W' ⊆ U := fun _ hp => ⟨hp.1, hp.2.1⟩
  have hgMap' : MapsTo g Ω (B ∩ W') := by
    intro y hy
    have hP := hgMap (hΩY hy)
    have hAdd : add (g y) = y := hInv.2 (hΩY hy)
    have hGΩ : add (g y) ∈ Ω := by rwa [hAdd]
    exact ⟨hP.1, hP.2, hGΩ⟩
  have hBij : BijOn add (B ∩ W') Ω :=
    ⟨fun _ hp => hp.2.2, hInj.mono hSub, fun _ hy => ⟨g _, hgMap' hy, hInv.2 (hΩY hy)⟩⟩
  exact ⟨W', hW'Def, hW'Open, hZero', Ω, hΩDef, hΩOpen, hAΩ, g,
    S.definable_restrict hΩY hΩDef hg, hgDiff, hgMap', hBij, fun _ hp => hInv.1 (hSub hp),
    fun _ hy => hInv.2 (hΩY hy)⟩

end IsDefinableSmoothManifold

/-- The Euclidean normal tube of a locally charted manifold with variable radius. -/
def manifoldNormalTube {n : ℕ} (A : Set (Rn n)) (ε : Rn n → ℝ) : Set (Rn n × Rn n) :=
  {p ∈ manifoldNormalBundle A | dotProduct p.2 p.2 < ε p.1 ^ 2}

namespace IsDefinableSmoothManifold

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- Coste 6.11. A definable smooth manifold of order at least two has a
definable Euclidean tubular neighborhood with a smooth positive radius. -/
theorem exists_definable_euclidean_tubularNeighborhood (hM : IsDefinableSmoothManifold S k d A)
    (hk : 1 < k) :
    ∃ ε : Rn n → ℝ, S.DefinableMap A ε ∧ ContDiffOn ℝ k ε A ∧ (∀ x ∈ A, 0 < ε x) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ (k - 1 : ℕ) g Ω ∧
          MapsTo g Ω (manifoldNormalTube A ε) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalTube A ε) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (manifoldNormalTube A ε) Ω := by
  obtain ⟨W, hWDef, hWOpen, hZero, Ω, _, hΩOpen, _, g, hgDef, hgDiff, hgMap, hBij, hInv⟩ :=
    hM.exists_definable_tubularNeighborhood (r := k - 1) (by omega) (by omega)
  obtain ⟨ψ, hψDef, hψ, hψPos, hFits⟩ :=
    S.exists_definable_continuous_radius_for_open hWDef hWOpen (fun x hx => (hZero x hx).2)
  obtain ⟨E⟩ := S.exists_smoothExhaustion_of_isLocallyClosed k hM.definable_carrier hM.isLocallyClosed
  obtain ⟨ε, hεDef, hεSmooth, hεBounds⟩ := E.exists_positive_minorant_of_continuousOn
    (S.definable_restrict (subset_univ A) hM.definable_carrier hψDef) hψ.continuousOn hψPos
  have hFits' : manifoldNormalTube A ε ⊆ W := by
    intro p hp
    have hεPos := (hεBounds p.1 hp.1.1).1
    have hLen : ‖p.2‖ < ε p.1 :=
      (sq_lt_sq₀ (norm_nonneg _) hεPos.le).mp ((norm_sq_le_dotProduct_self p.2).trans_lt hp.2)
    exact hFits p.1 hp.1.1 p.2 (hLen.trans (hεBounds p.1 hp.1.1).2)
  have hId : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hLengthDef : S.DefinableMap (univ : Set (Rn n)) (fun v => dotProduct v v) :=
    OMinStructure.definableMap_dotProduct (S := S) (A := (univ : Set (Rn n))) S.definable_univ hId hId
  have hLength : Continuous (fun v : Rn n => dotProduct v v) := (contDiff_dotProduct_self 0).continuous
  have hεSqDef : S.DefinableMap A (fun x => ε x ^ 2) := by
    simpa only [pow_two] using OMinStructure.definableMap_mul hεDef hεDef
  have hεSqPos (x : Rn n) (hx : x ∈ A) : 0 < ε x ^ 2 := pow_pos (hεBounds x hx).1 _
  obtain ⟨Ω', _, hΩ'Def, hΩ'Open, hAΩ', hgDef', hgDiff', hgMap', hBij', hInv'⟩ :=
    S.restrict_normalAddition_to_sublevel (fun _ hp => hp.1) hΩOpen hgDef hgDiff hgMap hBij hInv hZero
      hLengthDef hLength (by simp [dotProduct]) hεSqDef (hεSmooth.continuousOn.pow 2) hεSqPos hFits'
  exact ⟨ε, hεDef, hεSmooth, fun x hx => (hεBounds x hx).1, Ω', hΩ'Def, hΩ'Open, hAΩ',
    g, hgDef', hgDiff', hgMap', hBij', hInv'⟩

end IsDefinableSmoothManifold

end LeanOMIN
