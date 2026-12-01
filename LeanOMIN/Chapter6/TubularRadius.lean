import LeanOMIN.Chapter6.TubularNeighborhood
import LeanOMIN.Chapter2.VerticalMonotonicity
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Function

namespace LeanOMIN

/-- Distance from a point to a nonempty definable set is a definable map. -/
theorem OMinStructure.definableMap_infDist (S : OMinStructure) {m : ℕ}
    {C : Set (Rn m)} (hC : S.Definable C) (hNe : C.Nonempty) :
    S.DefinableMap (univ : Set (Rn m)) (fun x => Metric.infDist x C) := by
  let D := (univ : Set (Rn m)) ×ˢ C
  let g (p : Rn m × Rn m) : Rn m × ℝ := (p.1, -dist p.1 p.2)
  let R := g '' D
  have hD : DefinableSetOf S.Definable D := S.definable_prod S.definable_univ hC
  have hFirst : S.DefinableMap D Prod.fst :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb m) hD
  have hSecond : S.DefinableMap D Prod.snd :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb m) hD
  have hg : S.DefinableMap D g :=
    S.definableMap_prodMk hFirst (definableMap_neg (definableMap_dist hFirst hSecond))
  have hR : DefinableSetOf S.Definable R := S.definable_image hg
  have he (x : Rn m) : {t : ℝ | (x, t) ∈ R} = (fun y => -dist x y) '' C := by
    ext t
    constructor
    · rintro ⟨⟨z, y⟩, hy, hEq⟩
      have h := congrArg Prod.fst hEq
      change z = x at h
      subst z
      exact ⟨y, hy.2, congrArg Prod.snd hEq⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(x, y), ⟨mem_univ _, hy⟩, rfl⟩
  have hLUB (x : Rn m) : IsLUB {t : ℝ | (x, t) ∈ R} (-Metric.infDist x C) := by
    rw [he x]
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      exact neg_le_neg (Metric.infDist_le_dist_of_mem hy)
    · intro b hb
      have hLower : -b ∈ lowerBounds ((dist x ·) '' C) := by
        rintro _ ⟨y, hy, rfl⟩
        have h : -dist x y ≤ b := hb (mem_image_of_mem _ hy)
        linarith
      linarith [(Metric.isGLB_infDist hNe).2 hLower]
  have hNonempty (x : Rn m) : {t : ℝ | (x, t) ∈ R}.Nonempty := by
    rw [he x]
    exact hNe.image _
  have hSup := S.definableFiberSup hR S.definable_univ (fun x _ => hNonempty x)
    (fun x _ => ⟨_, (hLUB x).1⟩)
  have hd := definableMap_neg hSup
  have hEq : (fun x => -sSup {t : ℝ | (x, t) ∈ R}) = fun x => Metric.infDist x C := by
    funext x
    rw [(hLUB x).csSup_eq (hNonempty x), neg_neg]
  rwa [hEq] at hd

/-- An open definable neighborhood of the zero section has a positive
definable continuous radius on its base. -/
theorem OMinStructure.exists_definable_continuous_radius_for_open (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} {W : Set (Rn n × Rn n)} (hW : DefinableSetOf S.Definable W)
    (hOpen : IsOpen W) (hZero : ∀ x ∈ A, (x, 0) ∈ W) :
    ∃ ε : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) ε ∧ Continuous ε ∧
      (∀ x ∈ A, 0 < ε x) ∧ ∀ x ∈ A, ∀ v, ‖v‖ < ε x → (x, v) ∈ W := by
  let E := (encodeSet (Rn n × Rn n) W)ᶜ
  let center : Rn n → Rn (n + n) := fun x => Fin.append x (0 : Rn n)
  have hPoint (x v : Rn n) : Fin.append x v ∈ encodeSet (Rn n × Rn n) W ↔ (x, v) ∈ W := by
    change (splitAtEquiv n n (Fin.append x v)) ∈ W ↔ _
    rw [splitAtEquiv_fin_append]
  rcases E.eq_empty_or_nonempty with hEmpty | hNE
  · refine ⟨fun _ => 1, S.definable_const _ 1 S.definable_univ, continuous_const, fun _ _ => zero_lt_one, ?_⟩
    intro x _ v _
    apply (hPoint x v).mp
    by_contra hn
    have he : Fin.append x v ∈ E := hn
    rwa [hEmpty] at he
  · have hE : S.Definable E := S.definable_compl hW
    let e := Fin.appendHomeomorph (X := ℝ) n n
    have he : (e : Rn n × Rn n → Rn (n + n)) = RnEncoding.equiv (α := Rn n × Rn n) := by
      funext p
      exact (splitAtEquiv_symm_apply p.1 p.2).symm
    have hEncode : encodeSet (Rn n × Rn n) W = e '' W := by
      rw [he, Equiv.image_eq_preimage_symm]
      rfl
    have hEClosed : IsClosed E := by
      change IsClosed (encodeSet (Rn n × Rn n) W)ᶜ
      rw [hEncode]
      exact (e.isOpenMap W hOpen).isClosed_compl
    have hCenterDef : S.DefinableMap (univ : Set (Rn n)) center :=
      S.definableMap_graphCell_section (S.definable_const _ (0 : Rn n) S.definable_univ)
    have hCenter : Continuous center :=
      (Fin.continuous_append n n).comp (continuous_id.prodMk continuous_const)
    let ε (x : Rn n) := Metric.infDist (center x) E * (1 / 2 : ℝ)
    have hDistDef := S.definable_comp hCenterDef (S.definableMap_infDist hE hNE) (mapsTo_univ _ _)
    have hεDef : S.DefinableMap (univ : Set (Rn n)) ε :=
      definableMap_mul hDistDef (S.definable_const _ (1 / 2 : ℝ) S.definable_univ)
    have hε : Continuous ε := ((Metric.continuous_infDist_pt E).comp hCenter).mul continuous_const
    have hDistance (x : Rn n) (hx : x ∈ A) : 0 < Metric.infDist (center x) E := by
      exact (hEClosed.notMem_iff_infDist_pos hNE).mp (fun h => h ((hPoint x 0).mpr (hZero x hx)))
    have hPos (x : Rn n) (hx : x ∈ A) : 0 < ε x := mul_pos (hDistance x hx) (by norm_num)
    refine ⟨ε, hεDef, hε, hPos, ?_⟩
    intro x hx v hv
    have hvDist : dist (0 : Rn n) v < ε x := by simpa only [dist_zero_left] using hv
    have hFar : dist (center x) (Fin.append x v) < ε x := by
      refine (dist_pi_lt_iff (hPos x hx)).mpr fun j => Fin.addCases ?_ ?_ j
      · intro i
        simpa only [center, Fin.append_left, dist_self] using hPos x hx
      · intro i
        simpa only [center, Fin.append_right] using (dist_pi_lt_iff (hPos x hx)).mp hvDist i
    have hLt : ε x < Metric.infDist (center x) E := by
      change Metric.infDist (center x) E * (1 / 2 : ℝ) < _
      linarith [hDistance x hx]
    exact (hPoint x v).mp (not_not.mp (Metric.notMem_of_dist_lt_infDist (hFar.trans hLt)))

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

/-- The strict sublevel set of a function of the normal vector with a
threshold depending on the base point. -/
def normalSublevel (T : SmoothCellChart S k d A)
    (length ε : Rn n → ℝ) : Set (Rn n × Rn n) :=
  {p ∈ T.normalBundle | length p.2 < ε p.1}

/-- Normal vectors whose lengths lie below the prescribed radius at their base point. -/
def normalTube (T : SmoothCellChart S k d A) (ε : Rn n → ℝ) : Set (Rn n × Rn n) :=
  T.normalSublevel norm ε

end SmoothCellChart

/-- Restriction of a tubular neighborhood by a continuous definable
inequality between a function of the normal vector and a positive threshold. -/
theorem OMinStructure.restrict_normalAddition_to_sublevel (S : OMinStructure) {n r : ℕ}
    {A : Set (Rn n)} {B W : Set (Rn n × Rn n)} {Ω : Set (Rn n)} {g : Rn n → Rn n × Rn n}
    (hBase : MapsTo Prod.fst B A)
    (hΩOpen : IsOpen Ω)
    (hgDef : S.DefinableMap Ω g) (hgDiff : ContDiffOn ℝ r g Ω)
    (hgMap : MapsTo g Ω (B ∩ W))
    (hBij : BijOn (fun p : Rn n × Rn n => p.1 + p.2) (B ∩ W) Ω)
    (hInv : InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (B ∩ W) Ω)
    (hZero : ∀ x ∈ A, (x, 0) ∈ B ∩ W)
    {length ε : Rn n → ℝ} (hLengthDef : S.DefinableMap (univ : Set (Rn n)) length)
    (hLength : Continuous length) (hLengthZero : length 0 = 0)
    (hεDef : S.DefinableMap A ε) (hε : ContinuousOn ε A)
    (hεPos : ∀ x ∈ A, 0 < ε x) (hFits : {p ∈ B | length p.2 < ε p.1} ⊆ W) :
    ∃ Ω' : Set (Rn n), Ω' ⊆ Ω ∧ S.Definable Ω' ∧ IsOpen Ω' ∧ A ⊆ Ω' ∧
      S.DefinableMap Ω' g ∧ ContDiffOn ℝ r g Ω' ∧ MapsTo g Ω' {p ∈ B | length p.2 < ε p.1} ∧
      BijOn (fun p : Rn n × Rn n => p.1 + p.2) {p ∈ B | length p.2 < ε p.1} Ω' ∧
      InvOn g (fun p : Rn n × Rn n => p.1 + p.2) {p ∈ B | length p.2 < ε p.1} Ω' := by
  let C := {p ∈ B | length p.2 < ε p.1}
  let Ω' := {y ∈ Ω | length (g y).2 < ε (g y).1}
  have hSub : Ω' ⊆ Ω := fun _ hy => hy.1
  have hTubeSub : C ⊆ B ∩ W := fun _ hp => ⟨hp.1, hFits hp⟩
  have hFirstMap : MapsTo (fun y => (g y).1) Ω A := fun _ hy => hBase (hgMap hy).1
  have hFirstDef : S.DefinableMap Ω (fun y => (g y).1) :=
    S.definable_comp hgDef (S.definableMap_coordinateEmbedding (Fin.castAddEmb n) S.definable_univ)
      (mapsTo_univ _ _)
  have hSecondDef : S.DefinableMap Ω (fun y => (g y).2) :=
    S.definable_comp hgDef (S.definableMap_coordinateEmbedding (Fin.natAddEmb n) S.definable_univ)
      (mapsTo_univ _ _)
  have hNormDef : S.DefinableMap Ω (fun y => length (g y).2) :=
    S.definable_comp hSecondDef hLengthDef (mapsTo_univ _ _)
  have hRadDef := S.definable_comp hFirstDef hεDef hFirstMap
  have hΩ'Def : S.Definable Ω' := S.definable_lt_of_definableMaps hNormDef hRadDef
  have hNorm : ContinuousOn (fun y => length (g y).2) Ω :=
    hLength.comp_continuousOn hgDiff.continuousOn.snd
  have hRad : ContinuousOn (fun y => ε (g y).1) Ω := hε.comp hgDiff.continuousOn.fst hFirstMap
  have hΩ'Open : IsOpen Ω' :=
    (hNorm.prodMk hRad).isOpen_inter_preimage hΩOpen (isOpen_lt continuous_fst continuous_snd)
  have hAΩ' : A ⊆ Ω' := by
    intro x hx
    have hMem := hBij.mapsTo (hZero x hx)
    have hEq := hInv.1 (hZero x hx)
    simp only [add_zero] at hMem hEq
    exact ⟨hMem, by simpa only [hEq, hLengthZero] using hεPos x hx⟩
  have hGMap : MapsTo g Ω' C := fun _ hy => ⟨(hgMap hy.1).1, hy.2⟩
  have hBij' : BijOn (fun p : Rn n × Rn n => p.1 + p.2) C Ω' := by
    refine ⟨?_, hBij.injOn.mono hTubeSub, fun _ hy => ⟨g _, hGMap hy, hInv.2 hy.1⟩⟩
    intro p hp
    have hMem := hBij.mapsTo (hTubeSub hp)
    have hEq := hInv.1 (hTubeSub hp)
    change g (p.1 + p.2) = p at hEq
    exact ⟨hMem, by simpa only [hEq] using hp.2⟩
  exact ⟨Ω', hSub, hΩ'Def, hΩ'Open, hAΩ', S.definable_restrict hSub hΩ'Def hgDef,
    hgDiff.mono hSub, hGMap, hBij', fun _ hp => hInv.1 (hTubeSub hp), fun _ hy => hInv.2 hy.1⟩

namespace SmoothCellChart

variable {S : OMinStructure} {k d n : ℕ} {A : Set (Rn n)}

theorem restrict_tubularNeighborhood_to_sublevel (T : SmoothCellChart S k d A) {r : ℕ}
    {W : Set (Rn n × Rn n)} {Ω : Set (Rn n)} {g : Rn n → Rn n × Rn n}
    (hΩOpen : IsOpen Ω)
    (hgDef : S.DefinableMap Ω g) (hgDiff : ContDiffOn ℝ r g Ω)
    (hgMap : MapsTo g Ω (T.normalBundle ∩ W))
    (hBij : BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω)
    (hInv : InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω)
    (hZero : ∀ x ∈ A, (x, 0) ∈ T.normalBundle ∩ W)
    {length ε : Rn n → ℝ} (hLengthDef : S.DefinableMap (univ : Set (Rn n)) length)
    (hLength : Continuous length) (hLengthZero : length 0 = 0)
    (hεDef : S.DefinableMap A ε) (hε : ContinuousOn ε A)
    (hεPos : ∀ x ∈ A, 0 < ε x) (hFits : T.normalSublevel length ε ⊆ W) :
    ∃ Ω' : Set (Rn n), Ω' ⊆ Ω ∧ S.Definable Ω' ∧ IsOpen Ω' ∧ A ⊆ Ω' ∧
      S.DefinableMap Ω' g ∧ ContDiffOn ℝ r g Ω' ∧ MapsTo g Ω' (T.normalSublevel length ε) ∧
      BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalSublevel length ε) Ω' ∧
      InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalSublevel length ε) Ω' :=
  S.restrict_normalAddition_to_sublevel (fun _ hp => hp.1) hΩOpen hgDef hgDiff hgMap hBij hInv hZero
    hLengthDef hLength hLengthZero hεDef hε hεPos hFits

/-- A tubular neighborhood can be restricted to any smaller positive definable
continuous radius. -/
theorem restrict_tubularNeighborhood_to_radius (T : SmoothCellChart S k d A) {r : ℕ}
    {W : Set (Rn n × Rn n)} {Ω : Set (Rn n)} {g : Rn n → Rn n × Rn n}
    (hΩOpen : IsOpen Ω)
    (hgDef : S.DefinableMap Ω g) (hgDiff : ContDiffOn ℝ r g Ω)
    (hgMap : MapsTo g Ω (T.normalBundle ∩ W))
    (hBij : BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω)
    (hInv : InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalBundle ∩ W) Ω)
    (hZero : ∀ x ∈ A, (x, 0) ∈ T.normalBundle ∩ W)
    {ε : Rn n → ℝ} (hεDef : S.DefinableMap A ε) (hε : ContinuousOn ε A)
    (hεPos : ∀ x ∈ A, 0 < ε x) (hFits : T.normalTube ε ⊆ W) :
    ∃ Ω' : Set (Rn n), Ω' ⊆ Ω ∧ S.Definable Ω' ∧ IsOpen Ω' ∧ A ⊆ Ω' ∧
      S.DefinableMap Ω' g ∧ ContDiffOn ℝ r g Ω' ∧ MapsTo g Ω' (T.normalTube ε) ∧
      BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalTube ε) Ω' ∧
      InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalTube ε) Ω' := by
  have hId : S.DefinableMap (univ : Set (Rn n)) id :=
    S.definableMap_coordinateEmbedding (Embedding.refl (Fin n)) S.definable_univ
  have hNormDef : S.DefinableMap (univ : Set (Rn n)) norm := by
    simpa only [dist_zero_right, id_eq] using
      OMinStructure.definableMap_dist hId (S.definable_const _ (0 : Rn n) S.definable_univ)
  exact T.restrict_tubularNeighborhood_to_sublevel hΩOpen hgDef hgDiff hgMap hBij hInv hZero
    hNormDef continuous_norm norm_zero hεDef hε hεPos hFits

/-- Normal addition has a definable smooth inverse on a neighborhood with
a positive definable continuous normal radius. -/
theorem exists_definable_tubularNeighborhood_with_continuous_radius (T : SmoothCellChart S k d A)
    {r : ℕ} (hrPos : 0 < r) (hr : r + 1 ≤ k) :
    ∃ ε : Rn n → ℝ, S.DefinableMap (univ : Set (Rn n)) ε ∧ Continuous ε ∧
      (∀ x ∈ A, 0 < ε x) ∧
      ∃ Ω : Set (Rn n), S.Definable Ω ∧ IsOpen Ω ∧ A ⊆ Ω ∧
        ∃ g : Rn n → Rn n × Rn n, S.DefinableMap Ω g ∧ ContDiffOn ℝ r g Ω ∧
          MapsTo g Ω (T.normalTube ε) ∧
          BijOn (fun p : Rn n × Rn n => p.1 + p.2) (T.normalTube ε) Ω ∧
          InvOn g (fun p : Rn n × Rn n => p.1 + p.2) (T.normalTube ε) Ω := by
  obtain ⟨W, hWDef, hWOpen, hZero, Ω, _, hΩOpen, _, g, hgDef, hgDiff, hgMap, hBij, hInv⟩ :=
    T.exists_definable_tubularNeighborhood hrPos hr
  obtain ⟨ε, hεDef, hε, hεPos, hFits⟩ :=
    S.exists_definable_continuous_radius_for_open hWDef hWOpen (fun x hx => (hZero x hx).2)
  have hFits' : T.normalTube ε ⊆ W := fun p hp => hFits p.1 hp.1.1 p.2 hp.2
  obtain ⟨Ω', _, hΩ'Def, hΩ'Open, hAΩ', hgDef', hgDiff', hgMap', hBij', hInv'⟩ :=
    T.restrict_tubularNeighborhood_to_radius hΩOpen hgDef hgDiff hgMap hBij hInv hZero
      (S.definable_restrict (subset_univ A) T.definable_carrier hεDef) hε.continuousOn hεPos hFits'
  exact ⟨ε, hεDef, hε, hεPos, Ω', hΩ'Def, hΩ'Open, hAΩ', g, hgDef', hgDiff', hgMap', hBij', hInv'⟩

end SmoothCellChart

end LeanOMIN
