import LeanOMIN.Chapter5.NearLevelHardt
import LeanOMIN.Chapter5.RadialConeCoordinates

open Set Filter Function

namespace LeanOMIN

private theorem continuousOn_adjoinEuclideanCenter {n : ℕ} {a : Rn n} {B : Set (Rn n)}
    {f : Rn n → Rn n} (ha : a ∉ B) (hf : ContinuousOn f B)
    (hRadius : ∀ x ∈ B, euclideanRadius a (f x) = euclideanRadius a x) :
    ContinuousOn (piecewiseOn B f (fun _ => a)) (insert a B) := by
  let g := piecewiseOn B f (fun _ => a)
  have hga : g a = a := piecewiseOn_of_not_mem ha
  have hg (x : Rn n) (hx : x ∈ B) : g x = f x := piecewiseOn_of_mem hx
  have hRadial (x : Rn n) (hx : x ∈ insert a B) : euclideanRadius a (g x) = euclideanRadius a x := by
    rcases mem_insert_iff.mp hx with rfl | hx
    · rw [hga]
    · rw [hg x hx, hRadius x hx]
  intro x hx
  rcases mem_insert_iff.mp hx with he | hxB
  · subst x
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
    have hComp : ContinuousWithinAt (e ∘ g) (insert a B) a := by
      apply Metric.continuousWithinAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hSmall⟩ := Metric.continuousAt_iff.mp (continuous_euclideanRadius a).continuousAt ε hε
      refine ⟨δ, hδ, fun y hy hNear => ?_⟩
      have hY := hSmall hNear
      rw [euclideanRadius_self, Real.dist_eq, sub_zero, abs_of_nonneg (euclideanRadius_nonneg a y)] at hY
      change dist (e (g y)) (e (g a)) < ε
      rw [hga]
      change euclideanRadius a (g y) < ε
      rwa [hRadial y hy]
    have he : e.symm ∘ (e ∘ g) = g := funext fun y => e.symm_apply_apply (g y)
    have h := e.symm.continuous.continuousAt.comp_continuousWithinAt hComp
    rwa [he] at h
  · have hNear : B ∈ nhdsWithin x (insert a B) := by
      have hxNe : x ∈ ({a} : Set (Rn n))ᶜ := fun h => ha ((mem_singleton_iff.mp h) ▸ hxB)
      have hOpen : ({a} : Set (Rn n))ᶜ ∈ nhds x := isClosed_singleton.isOpen_compl.mem_nhds hxNe
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hOpen] with y hy hne
      exact (mem_insert_iff.mp hy).resolve_left (fun h => hne (mem_singleton_iff.mpr h))
    exact ((hf.congr hg) x hxB).mono_of_mem_nhdsWithin hNear

private theorem definableMap_adjoinEuclideanCenter {S : OMinStructure} {n : ℕ} {a : Rn n}
    {B : Set (Rn n)} {f : Rn n → Rn n} (ha : a ∉ B) (hB : DefinableSetOf S.Definable B)
    (hf : S.DefinableMap B f) : S.DefinableMap (insert a B) (piecewiseOn B f (fun _ => a)) := by
  have hOne : DefinableSetOf S.Definable ({a} : Set (Rn n)) := S.definable_singleton a
  have hDisj : Disjoint B ({a} : Set (Rn n)) := disjoint_left.mpr fun _ hx hy =>
    ha ((mem_singleton_iff.mp hy) ▸ hx)
  rw [insert_eq, union_comm]
  exact S.definable_piecewise hDisj hB hOne hf (S.definable_const _ a hOne)

/-- A Euclidean-radius-preserving homeomorphism extends over the common
center by fixing that point. -/
noncomputable def DefinableHomeomorph.adjoinEuclideanCenter {S : OMinStructure} {n : ℕ} {a : Rn n}
    {B C : Set (Rn n)} (e : DefinableHomeomorph S B C) (haB : a ∉ B) (haC : a ∉ C)
    (hRadius : ∀ x ∈ B, euclideanRadius a (e.forward x) = euclideanRadius a x) :
    DefinableHomeomorph S (insert a B) (insert a C) := by
  let f := piecewiseOn B e.forward (fun _ => a)
  let g := piecewiseOn C e.inverse (fun _ => a)
  have hf₀ : f a = a := piecewiseOn_of_not_mem haB
  have hg₀ : g a = a := piecewiseOn_of_not_mem haC
  have hf (x : Rn n) (hx : x ∈ B) : f x = e.forward x := piecewiseOn_of_mem hx
  have hg (x : Rn n) (hx : x ∈ C) : g x = e.inverse x := piecewiseOn_of_mem hx
  have hInvRadius (x : Rn n) (hx : x ∈ C) : euclideanRadius a (e.inverse x) = euclideanRadius a x := by
    have h := hRadius (e.inverse x) (e.maps_inverse hx)
    rwa [e.invOn.2 hx, eq_comm] at h
  refine ⟨f, g, ?_, ?_, ?_, definableMap_adjoinEuclideanCenter haB e.definable_source e.definable_forward,
    definableMap_adjoinEuclideanCenter haC e.definable_target e.definable_inverse,
    continuousOn_adjoinEuclideanCenter haB e.continuous_forward hRadius,
    continuousOn_adjoinEuclideanCenter haC e.continuous_inverse hInvRadius⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · rw [hf₀]
      exact mem_insert _ _
    · rw [hf x hx]
      exact mem_insert_of_mem _ (e.maps_forward hx)
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · rw [hg₀]
      exact mem_insert _ _
    · rw [hg x hx]
      exact mem_insert_of_mem _ (e.maps_inverse hx)
  · constructor
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · rw [hf₀, hg₀]
      · rw [hf x hx, hg _ (e.maps_forward hx), e.invOn.1 hx]
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · rw [hg₀, hf₀]
      · rw [hg x hx, hf _ (e.maps_inverse hx), e.invOn.2 hx]

/-- Coste, Exercise 5.23. Hardt triviality of the positive Euclidean levels
produces a local cone, with the original radius and boundary fixed. -/
theorem OMinStructure.exists_definable_localCone_of_hardt (S : OMinStructure) {n : ℕ}
    {A : Set (Rn n)} (hA : S.Definable A) {a : Rn n} (ha : a ∈ A) :
    ∃ r > 0, let B := {x ∈ A | euclideanRadius a x = r}
      let C := insert a (coneOver a B)
      ∃ e : DefinableHomeomorph S C {x ∈ A | euclideanRadius a x ≤ r},
        EqOn e.forward id B ∧ ∀ x ∈ C, euclideanRadius a (e.forward x) = euclideanRadius a x := by
  let d := euclideanRadius a
  have hd : S.DefinableMap A d := S.definable_restrict (subset_univ A) hA (S.definable_euclideanRadius a)
  obtain ⟨r, hr, T, hT, hFix⟩ :=
    S.exists_hardt_nearLevel hA hd (continuous_euclideanRadius a).continuousOn 0 zero_lt_one
  let B := {x ∈ A | d x = r}
  let U := {x ∈ A | d x ∈ Ioc 0 r}
  let C := coneOver a B \ {a}
  have hB : S.Definable B := S.definable_eq_of_definableMaps hd (S.definable_const A r hA)
  obtain ⟨M, hM, hFixM⟩ := S.exists_radialConeCoordinates hB hr.1 (fun _ h => h.2)
  let E := M.symm.trans T
  have hRadius (x : Rn n) (hx : x ∈ C) : d (E.forward x) = d x := by
    have hMaps := M.maps_inverse hx
    have h := hM (M.inverse x) hMaps
    rw [M.invOn.2 hx] at h
    exact (hT _ hMaps).trans h.symm
  have haC : a ∉ C := fun h => h.2 (mem_singleton a)
  have haU : a ∉ U := fun h => (lt_irrefl (0 : ℝ)) (by simpa only [d, euclideanRadius_self] using h.2.1)
  let e := E.adjoinEuclideanCenter haC haU hRadius
  have hCEq : insert a C = insert a (coneOver a B) := by
    unfold C
    rw [insert_eq, insert_eq, union_diff_self]
  have hUEq : insert a U = {x ∈ A | d x ≤ r} := by
    ext x
    constructor
    · intro hx
      rcases mem_insert_iff.mp hx with he | hx
      · subst x
        exact ⟨ha, by simpa only [d, euclideanRadius_self] using hr.1.le⟩
      · exact ⟨hx.1, hx.2.2⟩
    · rintro ⟨hx, hxr⟩
      rcases (euclideanRadius_nonneg a x).eq_or_lt with h | h
      · exact mem_insert_iff.mpr (Or.inl (euclideanRadius_eq_zero_iff.mp h.symm))
      · exact mem_insert_of_mem _ ⟨hx, h, hxr⟩
  have hMain : ∃ e : DefinableHomeomorph S (insert a C) (insert a U), EqOn e.forward id B ∧
      ∀ x ∈ insert a C, d (e.forward x) = d x := by
    refine ⟨e, ?_, ?_⟩
    · intro x hx
      have hp : (r, x) ∈ Ioc 0 r ×ˢ B := ⟨⟨hr.1, le_rfl⟩, hx⟩
      have hxC : x ∈ C := hFixM x hx ▸ M.maps_forward hp
      have hInv : M.inverse x = (r, x) := by
        have he : M.inverse (M.forward (r, x)) = (r, x) := M.invOn.1 hp
        simpa only [hFixM x hx] using he
      change piecewiseOn C E.forward (fun _ => a) x = x
      rw [piecewiseOn_of_mem hxC]
      change T.forward (M.inverse x) = x
      rw [hInv]
      exact hFix x hx
    · intro x hx
      rcases mem_insert_iff.mp hx with he | hx
      · subst x
        change d (piecewiseOn C E.forward (fun _ => a) a) = d a
        rw [piecewiseOn_of_not_mem haC]
      · change d (piecewiseOn C E.forward (fun _ => a) x) = d x
        rw [piecewiseOn_of_mem hx]
        exact hRadius x hx
  rw [hCEq, hUEq] at hMain
  exact ⟨r, hr.1, hMain⟩

end LeanOMIN
