import LeanOMIN.Chapter4.VerticalCoordinates
import LeanOMIN.Chapter4.TriangulationSections
import LeanOMIN.Chapter2.MultiCoordinateSplit

open Set Function Geometry

namespace LeanOMIN

/-- A map on the base, lifted by keeping the last coordinate fixed. -/
def liftBaseMap {n : ℕ} (f : Rn n → Rn n) (z : Rn (n + 1)) : Rn (n + 1) :=
  Fin.append (f (splitAtEquiv n 1 z).1) (splitAtEquiv n 1 z).2

@[simp] theorem liftBaseMap_append {n : ℕ} (f : Rn n → Rn n) (x : Rn n) (t : Rn 1) :
    liftBaseMap f (Fin.append x t) = Fin.append (f x) t := by simp [liftBaseMap]

private theorem liftBaseMap_conj {n : ℕ} (f : Rn n → Rn n) :
    liftBaseMap f = (appendRealLinearEquiv n) ∘
        (fun p : Rn n × ℝ => (f p.1, p.2)) ∘ (appendRealLinearEquiv n).symm := by
  ext z i
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendRealLinearEquiv n).surjective z
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp only [appendRealLinearEquiv_apply, liftBaseMap_append]

theorem prefixLinearMap_liftBaseMap {n : ℕ} (f : Rn n → Rn n) (z : Rn (n + 1)) :
    prefixLinearMap n (liftBaseMap f z) = f (prefixLinearMap n z) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendRealLinearEquiv n).surjective z
  rw [liftBaseMap_conj f]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, prefixLinearMap_appendReal]

theorem OMinStructure.definableMap_liftBaseMap (S : OMinStructure) {n : ℕ}
    {D : Set (Rn n)} {f : Rn n → Rn n} {B : Set (Rn (n + 1))}
    (hf : S.DefinableMap D f) (hB : S.Definable B) :
    S.DefinableMap (baseFiberPreimage D f B) (liftBaseMap f) := by
  have hP := S.definableBaseFiberPreimage hf hB
  have hF : S.DefinableMap (baseFiberPreimage D f B) (fun z => (splitAtEquiv n 1 z).1) :=
    S.definableMap_coordinateEmbedding (Fin.castAddEmb 1) hP
  have hS : S.DefinableMap (baseFiberPreimage D f B) (fun z => (splitAtEquiv n 1 z).2) :=
    S.definableMap_coordinateEmbedding (Fin.natAddEmb n) hP
  exact definableMap_append (S.definable_comp hF hf (fun _ hz => hz.1)) hS

theorem continuousOn_liftBaseMap {n : ℕ} {D : Set (Rn n)} {f : Rn n → Rn n}
    {B : Set (Rn (n + 1))} (hf : ContinuousOn f D) :
    ContinuousOn (liftBaseMap f) (baseFiberPreimage D f B) := by
  let e := appendRealLinearEquiv n
  let P := e ⁻¹' (baseFiberPreimage D f B)
  have hP : MapsTo (@Prod.fst (Rn n) ℝ) P D := by
    rintro ⟨x, t⟩ hp
    change e (x, t) ∈ baseFiberPreimage D f B at hp
    rw [appendRealLinearEquiv_apply] at hp
    exact (fin_append_mem_baseFiberPreimage.mp hp).1
  have hF : ContinuousOn (fun p : Rn n × ℝ => (f p.1, p.2)) P :=
    (hf.comp continuous_fst.continuousOn hP).prodMk continuous_snd.continuousOn
  have hEq : e '' P = baseFiberPreimage D f B := e.surjective.image_preimage _
  rw [liftBaseMap_conj, ← hEq]
  exact continuousOn_appendRealConjugate hF

theorem bijOn_liftBaseMap_baseFiberPreimage {n : ℕ} {D C : Set (Rn n)} {f : Rn n → Rn n}
    {B : Set (Rn (n + 1))} (hf : BijOn f D C) (hB : prefixProjection n 1 B ⊆ C) :
    BijOn (liftBaseMap f) (baseFiberPreimage D f B) B := by
  refine ⟨fun _ h => h.2, ?_, ?_⟩
  · intro p hp q hq h
    obtain ⟨⟨x, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective p
    obtain ⟨⟨y, u⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective q
    simp only [splitAtEquiv_symm_apply, liftBaseMap_append] at h hp hq ⊢
    have he := congrArg (splitAtEquiv n 1) h
    simp only [splitAtEquiv_fin_append] at he
    have hxy := hf.injOn (fin_append_mem_baseFiberPreimage.mp hp).1
      (fin_append_mem_baseFiberPreimage.mp hq).1 (congrArg Prod.fst he)
    have htu : t = u := congrArg Prod.snd he
    rw [hxy, htu]
  · intro z hz
    obtain ⟨⟨y, t⟩, rfl⟩ := (splitAtEquiv n 1).symm.surjective z
    rw [splitAtEquiv_symm_apply] at hz ⊢
    have hy : y ∈ C := hB ⟨t, hz⟩
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    exact ⟨Fin.append x t, fin_append_mem_baseFiberPreimage.mpr ⟨hx, hz⟩, liftBaseMap_append _ _ _⟩

/-- A definable continuous bijection on the target transports a triangulation
and every specified union of its open faces. -/
theorem DefinableTriangulation.transport_with_map {S : OMinStructure} {n : ℕ}
    {A B : Set (Rn n)} {sets targets : List (Set (Rn n))}
    {vertexCondition : Rn n → Prop} (T : DefinableTriangulation S A sets vertexCondition)
    {f : Rn n → Rn n}
    (hf : S.DefinableMap A f) (hfc : ContinuousOn f A) (hBij : BijOn f A B)
    (hTargets : ∀ X ∈ targets, ∃ Y ∈ sets, X = f '' Y) :
    ∃ U : DefinableTriangulation S B targets vertexCondition,
      U.complex = T.complex ∧ U.map = f ∘ T.map := by
  refine ⟨{
    complex := T.complex
    finite_faces := T.finite_faces
    rational_vertices := T.vertices_satisfy
    map := f ∘ T.map
    map_definable := S.definable_comp T.map_definable hf T.map_bijective.mapsTo
    map_continuous := hfc.comp T.map_continuous T.map_bijective.mapsTo
    map_bijective := hBij.comp T.map_bijective
    adapted := ?_ }, rfl, rfl⟩
  intro X hx
  obtain ⟨Y, hY, rfl⟩ := hTargets X hx
  obtain ⟨faces, hSub, he⟩ := T.adapted Y hY
  refine ⟨faces, hSub, ?_⟩
  rw [he]
  simp only [image_iUnion, image_image, Function.comp_def]

theorem DefinableTriangulation.transport {S : OMinStructure} {n : ℕ}
    {A B : Set (Rn n)} {sets targets : List (Set (Rn n))}
    {vertexCondition : Rn n → Prop} (T : DefinableTriangulation S A sets vertexCondition)
    {f : Rn n → Rn n}
    (hf : S.DefinableMap A f) (hfc : ContinuousOn f A) (hBij : BijOn f A B)
    (hTargets : ∀ X ∈ targets, ∃ Y ∈ sets, X = f '' Y) :
    Nonempty (DefinableTriangulation S B targets vertexCondition) := by
  obtain ⟨U, _, _⟩ := T.transport_with_map hf hfc hBij hTargets
  exact ⟨U⟩

end LeanOMIN
