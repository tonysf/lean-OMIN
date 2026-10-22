import LeanOMIN.Chapter2.Coste22Continuity

open Set

namespace LeanOMIN

/-! ### The finite discontinuity set of a definable strict monotone interval map -/

/-- Points whose values lie in the finite part of the image outside its interior. -/
def strictMonotoneContinuityExceptionSet (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioo a b ∧
    f x ∈ (f '' Set.Ioo a b) \ interior (f '' Set.Ioo a b)}

theorem strictMonotoneContinuityExceptionSet_subset_Ioo
    {f : ℝ → ℝ} {a b : ℝ} :
    strictMonotoneContinuityExceptionSet f a b ⊆ Set.Ioo a b := by
  intro x hx
  exact hx.1

/-- Injectivity makes the exceptional domain set finite because the non-interior part of the
definable image is finite. -/
theorem finite_strictMonotoneContinuityExceptionSet_of_injOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hinj : Set.InjOn f (Set.Ioo a b)) :
    (strictMonotoneContinuityExceptionSet f a b).Finite := by
  let I : Set ℝ := Set.Ioo a b
  let B : Set ℝ := f '' I
  let E : Set ℝ := B \ interior B
  have hBdef : DefinableSetOf S.Definable B := by
    simpa [B, I] using
      (definable_image_of_definableMap
        (S := S) (f := f) (a := a) (b := b) hf)
  have hEfin : E.Finite := by
    simpa [E] using S.finiteDiffInteriorReal hBdef
  let e : I ↪ ℝ :=
    ⟨fun x => f x, by
      intro x y hxy
      exact Subtype.ext (hinj x.2 y.2 hxy)⟩
  have hPre : (e ⁻¹' E).Finite := Set.Finite.preimage_embedding e hEfin
  have hImage : ((fun x : I => (x : ℝ)) '' (e ⁻¹' E)).Finite :=
    hPre.image (fun x : I => (x : ℝ))
  refine hImage.subset ?_
  intro x hx
  change x ∈ I ∧ f x ∈ E at hx
  exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩

theorem finite_strictMonotoneContinuityExceptionSet_of_strictMonoOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hmono : StrictMonoOn f (Set.Ioo a b)) :
    (strictMonotoneContinuityExceptionSet f a b).Finite :=
  finite_strictMonotoneContinuityExceptionSet_of_injOn hf
    (injOn_of_strictMonoOn hmono)

theorem finite_strictMonotoneContinuityExceptionSet_of_strictAntiOn
    {S : OMinStructure} {f : ℝ → ℝ} {a b : ℝ}
    (hf : DefinableMapOf S.Definable (Set.Ioo a b) f)
    (hanti : StrictAntiOn f (Set.Ioo a b)) :
    (strictMonotoneContinuityExceptionSet f a b).Finite :=
  finite_strictMonotoneContinuityExceptionSet_of_injOn hf
    (injOn_of_strictAntiOn hanti)

private theorem image_mem_nhds_of_not_mem_strictMonotoneContinuityExceptionSet
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hxgood : x ∉ strictMonotoneContinuityExceptionSet f a b) :
    f '' Set.Ioo a b ∈ nhds (f x) := by
  have hfxImage : f x ∈ f '' Set.Ioo a b := ⟨x, hx, rfl⟩
  have hfxInterior : f x ∈ interior (f '' Set.Ioo a b) := by
    by_contra hnot
    exact hxgood ⟨hx, hfxImage, hnot⟩
  exact mem_interior_iff_mem_nhds.mp hfxInterior

/-- Outside the finite exceptional set, a strictly increasing definable interval map is
continuous at the point. -/
theorem continuousAt_of_strictMonoOn_of_not_mem_exception
    {f : ℝ → ℝ} {a b x : ℝ}
    (hmono : StrictMonoOn f (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b)
    (hxgood : x ∉ strictMonotoneContinuityExceptionSet f a b) :
    ContinuousAt f x := by
  exact hmono.continuousAt_of_image_mem_nhds
    (isOpen_Ioo.mem_nhds hx)
    (image_mem_nhds_of_not_mem_strictMonotoneContinuityExceptionSet hx hxgood)

/-- Outside the same finite exceptional set, the antitone case is continuous as well. -/
theorem continuousAt_of_strictAntiOn_of_not_mem_exception
    {f : ℝ → ℝ} {a b x : ℝ}
    (hanti : StrictAntiOn f (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b)
    (hxgood : x ∉ strictMonotoneContinuityExceptionSet f a b) :
    ContinuousAt f x := by
  simpa using hanti.dual_right.continuousAt_of_image_mem_nhds
    (isOpen_Ioo.mem_nhds hx)
    (image_mem_nhds_of_not_mem_strictMonotoneContinuityExceptionSet hx hxgood)

end LeanOMIN
