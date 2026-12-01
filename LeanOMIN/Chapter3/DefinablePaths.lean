import LeanOMIN.Chapter2.DefinableCellCharts
import LeanOMIN.Chapter2.MultiCoordinateSplit
import LeanOMIN.Chapter3.ComponentPaths

open Set Function

namespace LeanOMIN

/-- A continuous definable map on the unit interval with prescribed endpoints and image. -/
structure DefinablePath (S : OMinStructure) {n : ℕ} (A : Set (Rn n)) (x y : Rn n) where
  toFun : ℝ → Rn n
  definable : S.DefinableMap (Icc 0 1) toFun
  continuousOn : ContinuousOn toFun (Icc 0 1)
  source : toFun 0 = x
  target : toFun 1 = y
  mapsTo : MapsTo toFun (Icc 0 1) A

namespace DefinablePath

variable {S : OMinStructure} {m n : ℕ} {A A' : Set (Rn n)} {B : Set (Rn m)}
  {x y z : Rn n}

/-- The constant path at a point of the set. -/
def refl (hx : x ∈ A) : DefinablePath S A x x where
  toFun := fun _ => x
  definable := S.definable_const _ x (S.definableIcc 0 1)
  continuousOn := continuousOn_const
  source := rfl
  target := rfl
  mapsTo := fun _ _ => hx

/-- A definable path is a topological path in the same set. -/
theorem joinedIn (p : DefinablePath S A x y) : JoinedIn A x y := by
  refine JoinedIn.ofLine p.continuousOn p.source p.target ?_
  rintro _ ⟨t, ht, rfl⟩
  exact p.mapsTo ht

theorem source_mem (p : DefinablePath S A x y) : x ∈ A := by
  rw [← p.source]
  exact p.mapsTo (left_mem_Icc.mpr zero_le_one)

theorem target_mem (p : DefinablePath S A x y) : y ∈ A := by
  rw [← p.target]
  exact p.mapsTo (right_mem_Icc.mpr zero_le_one)

def mono (p : DefinablePath S A x y) (h : A ⊆ A') : DefinablePath S A' x y where
  toFun := p.toFun
  definable := p.definable
  continuousOn := p.continuousOn
  source := p.source
  target := p.target
  mapsTo := fun _ ht => h (p.mapsTo ht)

/-- Postcomposition by a continuous definable map sends definable paths to definable paths. -/
def map (p : DefinablePath S A x y) {f : Rn n → Rn m}
    (hf : S.DefinableMap A f) (hc : ContinuousOn f A) (h : MapsTo f A B) :
    DefinablePath S B (f x) (f y) where
  toFun := f ∘ p.toFun
  definable := S.definable_comp p.definable hf p.mapsTo
  continuousOn := hc.comp p.continuousOn p.mapsTo
  source := congrArg f p.source
  target := congrArg f p.target
  mapsTo := h.comp p.mapsTo

/-- Precomposition by a continuous definable map preserving the unit interval. -/
def reparametrize (p : DefinablePath S A x y) {f : ℝ → ℝ}
    (hf : S.DefinableMap (Icc 0 1) f) (hc : ContinuousOn f (Icc 0 1))
    (h : MapsTo f (Icc 0 1) (Icc 0 1)) :
    DefinablePath S A (p.toFun (f 0)) (p.toFun (f 1)) where
  toFun := p.toFun ∘ f
  definable := S.definable_comp hf p.definable h
  continuousOn := p.continuousOn.comp hc h
  source := rfl
  target := rfl
  mapsTo := p.mapsTo.comp h

/-- Reversal of a definable path. -/
noncomputable def symm (p : DefinablePath S A x y) : DefinablePath S A y x := by
  let f : ℝ → ℝ := fun t => (-1) * t + 1
  have hf : S.DefinableMap (Icc 0 1) f :=
    S.definable_restrict (subset_univ _) (S.definableIcc 0 1) (S.definableRealAffine (-1) 1)
  have hc : Continuous f := (continuous_const.mul continuous_id).add continuous_const
  have h : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by dsimp [f]; linarith [ht.2], by dsimp [f]; linarith [ht.1]⟩
  have h0 : p.toFun (f 0) = y := by simpa [f] using p.target
  have h1 : p.toFun (f 1) = x := by simpa [f] using p.source
  simpa only [h0, h1] using p.reparametrize hf hc.continuousOn h

/-- Concatenation runs the first path on the first half of the unit interval. -/
noncomputable def trans (p : DefinablePath S A x y) (q : DefinablePath S A y z) :
    DefinablePath S A x z := by
  let L : Set ℝ := Icc 0 (1 / 2)
  let R : Set ℝ := Icc (1 / 2) 1
  let R' : Set ℝ := Icc 0 1 \ L
  let f : ℝ → ℝ := fun t => 2 * t + 0
  let g : ℝ → ℝ := fun t => 2 * t + (-1)
  have hL : DefinableSetOf S.Definable L := S.definableIcc 0 (1 / 2)
  have hR : DefinableSetOf S.Definable R := S.definableIcc (1 / 2) 1
  have hR' : DefinableSetOf S.Definable R' :=
    S.definable_inter (S.definableIcc 0 1) (S.definable_compl hL)
  have hLf : MapsTo f L (Icc 0 1) := by
    intro t ht
    exact ⟨by dsimp [f]; linarith [ht.1], by dsimp [f]; linarith [ht.2]⟩
  have hRg : MapsTo g R (Icc 0 1) := by
    intro t ht
    exact ⟨by dsimp [g]; linarith [ht.1], by dsimp [g]; linarith [ht.2]⟩
  have hRd : R' ⊆ R := by
    intro t ht
    refine ⟨?_, ht.1.2⟩
    exact le_of_not_ge (fun h => ht.2 ⟨ht.1.1, h⟩)
  have hLU : L ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hRU : R ⊆ Icc (0 : ℝ) 1 := fun _ ht => ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
  have hLR : L ∪ R = Icc (0 : ℝ) 1 := by
    refine (union_subset hLU hRU).antisymm ?_
    intro t ht
    by_cases h : t ≤ 1 / 2
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨le_of_not_ge h, ht.2⟩
  have hLR' : L ∪ R' = Icc (0 : ℝ) 1 := by
    refine (union_subset hLU diff_subset).antisymm ?_
    intro t ht
    by_cases h : t ∈ L
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  have hf : S.DefinableMap L f :=
    S.definable_restrict (subset_univ _) hL (S.definableRealAffine 2 0)
  have hg : S.DefinableMap R g :=
    S.definable_restrict (subset_univ _) hR (S.definableRealAffine 2 (-1))
  let r := piecewiseOn L (p.toFun ∘ f) (q.toFun ∘ g)
  have hrL : ∀ t ∈ L, r t = p.toFun (f t) := fun _ ht => piecewiseOn_of_mem ht
  have hrR : ∀ t ∈ R, r t = q.toFun (g t) := by
    intro t ht
    by_cases h : t ∈ L
    · have hhalf : t = 1 / 2 := le_antisymm h.2 ht.1
      rw [hrL t h, hhalf]
      norm_num [f, g, p.target, q.source]
    · exact piecewiseOn_of_not_mem h
  have hcF : Continuous f := (continuous_const.mul continuous_id).add continuous_const
  have hcG : Continuous g := (continuous_const.mul continuous_id).add continuous_const
  have hcL : ContinuousOn r L :=
    (p.continuousOn.comp hcF.continuousOn hLf).congr hrL
  have hcR : ContinuousOn r R :=
    (q.continuousOn.comp hcG.continuousOn hRg).congr hrR
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hLR']
    exact S.definable_piecewise (disjoint_left.mpr fun _ ht h => h.2 ht) hL hR'
      (S.definable_comp hf p.definable hLf)
      (S.definable_comp (S.definable_restrict hRd hR' hg) q.definable (hRg.mono_left hRd))
  · rw [← hLR]
    exact hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc
  · rw [hrL 0 (by norm_num [L])]
    norm_num [f, p.source]
  · rw [hrR 1 (by norm_num [R])]
    norm_num [g, q.target]
  · intro t ht
    rw [← hLR] at ht
    rcases ht with ht | ht
    · rw [hrL t ht]
      exact p.mapsTo (hLf ht)
    · rw [hrR t ht]
      exact q.mapsTo (hRg ht)

end DefinablePath

private theorem definableMap_of_coordinateRn_raw {S : OMinStructure} {d n : ℕ}
    {A : Set (Rn d)} {f : Rn d → Rn n} (hA : S.Definable A)
    (hf : ∀ i, S.DefinableScalarMap A (fun x => f x i)) : S.DefinableMap A f := by
  induction n with
  | zero =>
    convert S.definable_const A (0 : Rn 0) hA using 1
  | succ n ih =>
    have hprefix := ih (f := fun x i => f x i.castSucc) fun i => hf i.castSucc
    have hlast := OMinStructure.definableMap_scalarToRn1_iff.mpr (hf (Fin.last n))
    convert definableMap_append hprefix hlast using 1
    funext x j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change f x (Fin.natAdd n (0 : Fin 1)) =
        Fin.append (fun i : Fin n => f x i.castSucc) (scalarToRn1 (f x (Fin.last n)))
          (Fin.natAdd n (0 : Fin 1))
      rw [Fin.append_right]
      rfl
    · change f x (Fin.castAdd 1 i) =
        Fin.append (fun i : Fin n => f x i.castSucc) (scalarToRn1 (f x (Fin.last n)))
          (Fin.castAdd 1 i)
      rw [Fin.append_left]
      rfl

/-- A map into Euclidean space is definable if its coordinate maps are definable. -/
theorem OMinStructure.definableMap_of_coordinateRn {S : OMinStructure} {α : Type} [RnEncoding α]
    {n : ℕ} {A : Set α} {f : α → Rn n} (hA : DefinableSetOf S.Definable A)
    (hf : ∀ i, S.DefinableScalarMap A (fun x => f x i)) : S.DefinableMap A f := by
  change S.DefinableMap (encodeSet α A) (f ∘ (RnEncoding.equiv (α := α)).symm)
  exact definableMap_of_coordinateRn_raw hA hf

namespace DefinablePath

/-- The affine segment between two vectors in a Euclidean space. -/
noncomputable def segment {S : OMinStructure} {n : ℕ} (x y : Rn n) :
    DefinablePath S univ x y := by
  let f : ℝ → Rn n := fun t i => (y i - x i) * t + x i
  have hc : Continuous f :=
    continuous_pi fun _ => (continuous_const.mul continuous_id).add continuous_const
  refine ⟨f, ?_, hc.continuousOn, ?_, ?_, mapsTo_univ _ _⟩
  · apply OMinStructure.definableMap_of_coordinateRn (S.definableIcc 0 1)
    intro i
    change S.DefinableScalarMap (Icc (0 : ℝ) 1) (fun t => (y i - x i) * t + x i)
    exact S.definable_restrict (subset_univ _) (S.definableIcc 0 1)
      (S.definableRealAffine (y i - x i) (x i))
  · funext i
    simp [f]
  · funext i
    simp [f]

/-- A definable Euclidean chart gives a definable path between points in its image. -/
noncomputable def ofChart {S : OMinStructure} {m n : ℕ} {A : Set (Rn n)}
    (e : Rn m ≃ₜ A) (he : S.DefinableMap univ (fun u => (e u).val))
    {x y : Rn n} (hx : x ∈ A) (hy : y ∈ A) : DefinablePath S A x y := by
  let p := (segment (S := S) (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)).map he
    (continuous_subtype_val.comp e.continuous).continuousOn (fun u _ => (e u).property)
  simpa only [e.apply_symm_apply] using p

end DefinablePath

/-- Any two points in a recursive cylindrical cell admit a definable path in the cell. -/
theorem IsCylindricalCell.nonempty_definablePath {S : OMinStructure} [DefinableRealField S]
    {n : ℕ} {c : CellOf S.Definable n} (hc : IsCylindricalCell S c)
    {x y : Rn n} (hx : x ∈ c.carrier) (hy : y ∈ c.carrier) :
    Nonempty (DefinablePath S c.carrier x y) := by
  obtain ⟨e, he⟩ := hc.exists_definableHomeomorph
  exact ⟨DefinablePath.ofChart e he hx hy⟩

namespace OMinStructure

/-- A relative closure point can be joined to the set by a definable path. -/
theorem exists_definablePath_of_mem_closure (S : OMinStructure) [DefinableRealField S] {n : ℕ}
    {C A : Set (Rn n)} {x : Rn n} (hC : S.Definable C) (hCA : C ⊆ A)
    (hx : x ∈ A) (hxC : x ∈ closure C) :
    ∃ y ∈ C, Nonempty (DefinablePath S A x y) := by
  obtain ⟨γ, hdef, hcont, hzero, hmem⟩ :=
    S.curveSelection_of_definableChoice (fun h => S.definableChoice_of_cellDecomposition h) hC hxC
  let f : ℝ → ℝ := fun t => (1 / 2) * t + 0
  have hf : S.DefinableMap (Icc 0 1) f :=
    S.definable_restrict (subset_univ _) (S.definableIcc 0 1) (S.definableRealAffine (1 / 2) 0)
  have hc : Continuous f := (continuous_const.mul continuous_id).add continuous_const
  have hrescale : MapsTo f (Icc 0 1) (Ico 0 1) := by
    intro t ht
    exact ⟨by dsimp [f]; linarith [ht.1], by dsimp [f]; linarith [ht.2]⟩
  refine ⟨γ (f 1), hmem (by norm_num [f, mem_Ioo]), ⟨γ ∘ f, S.definable_comp hf hdef hrescale,
    hcont.comp hc.continuousOn hrescale, by simpa [f] using hzero, rfl, ?_⟩⟩
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · have ht0 : t = 0 := h.symm
    simpa [f, ht0, hzero] using hx
  · exact hCA (hmem ⟨by dsimp [f]; linarith, (hrescale ht).2⟩)

/-- Definable and topological paths determine the same components of a definable set. -/
theorem nonempty_definablePath_iff_mem_connectedComponentIn (S : OMinStructure)
    [DefinableRealField S] {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A)
    {x y : Rn n} : Nonempty (DefinablePath S A x y) ↔ y ∈ connectedComponentIn A x := by
  constructor
  · rintro ⟨p⟩
    rw [← S.pathComponentIn_eq_connectedComponentIn hA]
    exact p.joinedIn
  · intro hy
    obtain ⟨D, hD, hCells⟩ := (S.chapter2 n).2.2.1 [A] (by simpa using hA)
    apply D.connectedComponentIn_subset_of_relation hD
      (r := fun u v => Nonempty (DefinablePath S A u v))
      (fun _ hu => ⟨DefinablePath.refl hu⟩)
      (fun _ _ ⟨p⟩ => ⟨p.symm⟩)
      (fun {_ _ _} ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩)
      (fun {_ _} ⟨p⟩ => p.target_mem) _ _ x hy
    · intro c hc hcA u v hu hv
      obtain ⟨p⟩ := (hCells c hc).nonempty_definablePath hu hv
      exact ⟨p.mono hcA⟩
    · intro c _ hcA z hzcl hzA
      obtain ⟨w, hwc, ⟨p⟩⟩ := S.exists_definablePath_of_mem_closure c.definable hcA hzA hzcl
      exact ⟨w, hwc, ⟨p.symm⟩⟩

/-- Any two points in a connected component admit a definable path in that component. -/
theorem nonempty_definablePath_connectedComponentIn (S : OMinStructure) [DefinableRealField S]
    {n : ℕ} {A : Set (Rn n)} (hA : S.Definable A) {x u v : Rn n}
    (hu : u ∈ connectedComponentIn A x) (hv : v ∈ connectedComponentIn A x) :
    Nonempty (DefinablePath S (connectedComponentIn A x) u v) :=
  (S.nonempty_definablePath_iff_mem_connectedComponentIn (S.definableConnectedComponentIn hA x)).mpr
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hu (subset_refl _) hv)

end OMinStructure

end LeanOMIN
