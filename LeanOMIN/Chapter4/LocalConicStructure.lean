import LeanOMIN.Chapter4.FunctionTriangulation
import LeanOMIN.Chapter4.SimplicialSublevel

open Set Function Geometry

namespace LeanOMIN

/-- A nonnegative definable radius with a unique zero and homogeneous
behavior along rays has a conical sublevel at that point. -/
theorem OMinStructure.exists_definable_conicalSublevel (S : OMinStructure)
    {n : ℕ} {X : Set (Rn n)} (hX : S.Definable X) (hCompact : IsCompact X)
    {f : Rn n → ℝ} (hf : S.DefinableMap X f) (hfc : ContinuousOn f X) {a : Rn n}
    (ha : a ∈ X) (ha0 : f a = 0) (hNonneg : ∀ x ∈ X, 0 ≤ f x)
    (hUnique : ∀ x ∈ X, f x = 0 → x = a)
    (hScale : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, f (conePoint a t x) = t * f x) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      let B := {x ∈ X | f x = r}
      let C := insert a (coneOver a B)
      ∃ g : Rn n → Rn n, S.DefinableMap C g ∧ ContinuousOn g C ∧
        BijOn g C {x ∈ X | f x ≤ r} ∧ EqOn g id B ∧ EqOn (f ∘ g) f C := by
  obtain ⟨T⟩ := S.exists_definableFunctionTriangulation_of_isCompact hX hCompact hf hfc [] (by simp)
  let L : Rn (1 + n) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin (1 + n))
  have hL : Continuous L := continuous_apply 0
  have hCoord {z : Rn (1 + n)} (hz : z ∈ T.complex.space) : f (T.map z) = L z :=
    T.coordinate_eq hz
  obtain ⟨w, hw, hwa⟩ := T.map_bijective.surjOn ha
  have hw0 : L w = 0 := (hCoord hw).symm.trans (hwa ▸ ha0)
  have hModelNonneg (z : Rn (1 + n)) (hz : z ∈ T.complex.space) : 0 ≤ L z :=
    hCoord hz ▸ hNonneg _ (T.map_bijective.mapsTo hz)
  have hModelUnique (z : Rn (1 + n)) (hz : z ∈ T.complex.space) (hz0 : L z = 0) : z = w :=
    T.map_bijective.injOn hz hw
      ((hUnique _ (T.map_bijective.mapsTo hz) ((hCoord hz).trans hz0)).trans hwa.symm)
  obtain ⟨_, r, hr, hr1, hCone, hModelRays⟩ :=
    exists_coneRepresentation_simplicialSublevel T.complex T.finite_faces L hw hw0 hModelNonneg hModelUnique
  let D := {z ∈ T.complex.space | L z = r}
  let Q := {z ∈ T.complex.space | L z ≤ r}
  let B := {x ∈ X | f x = r}
  let C := insert a (coneOver a B)
  have hDcompact : IsCompact D := by
    refine T.isCompact_space.of_isClosed_subset (T.isCompact_space.isClosed.inter ?_) inter_subset_left
    exact isClosed_eq hL continuous_const
  have hBcompact : IsCompact B := by
    have hc : ContinuousOn (fun x => (f x, r)) X := hfc.prodMk continuousOn_const
    have hClosed : IsClosed B :=
      hc.preimage_isClosed_of_isClosed hCompact.isClosed (isClosed_diagonal : IsClosed (diagonal ℝ))
    exact hCompact.of_isClosed_subset hClosed (fun _ hx => hx.1)
  have hBDef : S.Definable B := S.definable_eq_of_definableMaps hf (S.definable_const _ r hX)
  have hSpaceDef : S.Definable T.complex.space := by
    rw [← prefixProjection_graphCell T.complex.space T.map]
    exact S.definable_projection (S.definableGraphCell T.map_definable)
  have hSpaceDef' : DefinableSetOf S.Definable T.complex.space := hSpaceDef
  have hDDef : S.Definable D :=
    S.definable_eq_of_definableMaps
      (S.definable_restrict (subset_univ T.complex.space) hSpaceDef'
        (S.definableCoordinateEval (0 : Fin (1 + n))))
      (S.definable_const T.complex.space r hSpaceDef')
  have hMapD : BijOn T.map D B := by
    refine ⟨?_, T.map_bijective.injOn.mono (fun _ hz => hz.1), ?_⟩
    · intro z hz
      exact ⟨T.map_bijective.mapsTo hz.1, (hCoord hz.1).trans hz.2⟩
    · intro x hx
      obtain ⟨z, hz, he⟩ := T.map_bijective.surjOn hx.1
      refine ⟨z, ⟨hz, ?_⟩, he⟩
      rw [← hCoord hz, he]
      exact hx.2
  have hMapQ : BijOn T.map Q {x ∈ X | f x ≤ r} := by
    refine ⟨?_, T.map_bijective.injOn.mono (fun _ hz => hz.1), ?_⟩
    · intro z hz
      exact ⟨T.map_bijective.mapsTo hz.1, (hCoord hz.1).trans_le hz.2⟩
    · intro x hx
      obtain ⟨z, hz, he⟩ := T.map_bijective.surjOn hx.1
      refine ⟨z, ⟨hz, ?_⟩, he⟩
      rw [← hCoord hz, he]
      exact hx.2
  let ρ := invFunOn T.map D
  have hρDef : S.DefinableMap B ρ :=
    S.definableMap_invFunOn (S.definable_restrict (fun _ hz => hz.1) hDDef T.map_definable) hMapD
  have hρCont : ContinuousOn ρ B :=
    continuousOn_invFunOn_of_compact_bijOn hDcompact (T.map_continuous.mono (fun _ hz => hz.1)) hMapD
  have hρBij : BijOn ρ B D :=
    hMapD.invOn_invFunOn.symm.bijOn hMapD.surjOn.mapsTo_invFunOn hMapD.mapsTo
  have haB : a ∉ B := fun h => hr.ne' (h.2.symm.trans ha0)
  have hwD : w ∉ D := fun h => hr.ne' (h.2.symm.trans hw0)
  have hRays : HasUniqueRays a B := by
    intro s t hs ht x y hx hy he
    have hL : s * r = t * r := by
      have hh := congrArg f he
      simpa only [hScale s ⟨hs.1.le, hs.2⟩ x hx.1, hScale t ⟨ht.1.le, ht.2⟩ y hy.1,
        hx.2, hy.2] using hh
    have hEq : s = t := mul_right_cancel₀ hr.ne' hL
    exact ⟨hEq, conePoint_injective_right _ hs.1.ne' (hEq.symm ▸ he)⟩
  obtain ⟨e, heDef, heCont, heBij, hea, heBase, heRay⟩ :=
    S.exists_definable_coneMap_withVertex hBDef hBcompact haB hwD hρDef hρCont hρBij hRays hModelRays
  have hConeQ : Q = insert w (coneOver w D) := hCone
  have heQ : BijOn e C Q := hConeQ.symm ▸ heBij
  have heSpace : MapsTo e C T.complex.space := heQ.mapsTo.mono_right (fun _ hz => hz.1)
  refine ⟨r, hr, hr1, T.map ∘ e, S.definable_comp heDef T.map_definable heSpace,
    T.map_continuous.comp heCont heSpace, hMapQ.comp heQ, ?_, ?_⟩
  · intro x hx
    change T.map (e x) = x
    rw [heBase hx]
    exact hMapD.surjOn.rightInvOn_invFunOn hx
  · intro x hx
    rcases mem_insert_iff.mp hx with heq | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    · change f (T.map (e x)) = f x
      rw [heq, hea, hwa]
    have htI : t ∈ Icc (0 : ℝ) 1 := ht
    have hyB : y ∈ B := hy
    change f (T.map (e (conePoint a t y))) = f (conePoint a t y)
    have hxe : conePoint a t y ∈ C := mem_insert_of_mem _ ⟨(t, y), ⟨htI, hyB⟩, rfl⟩
    calc
      _ = L (e (conePoint a t y)) := hCoord (heSpace hxe)
      _ = L (conePoint w t (ρ y)) := congrArg L (heRay t htI y hyB)
      _ = t * r := by rw [linearMap_conePoint_of_zero L hw0, (hρBij.mapsTo hyB).2]
      _ = _ := by rw [hScale t htI y hyB.1, hyB.2]

/-- Coste, Theorem 4.10. A closed definable set is locally a cone on its
intersection with a sphere, with boundary points fixed and distance to
the vertex preserved. The cone contains its vertex even for an empty base. -/
theorem OMinStructure.exists_definable_localCone (S : OMinStructure) {n : ℕ} {A : Set (Rn n)}
    (hA : S.Definable A) (hClosed : IsClosed A) {a : Rn n} (ha : a ∈ A) :
    ∃ r : ℝ, 0 < r ∧
      let B := A ∩ Metric.sphere a r
      let C := insert a (coneOver a B)
      ∃ g : Rn n → Rn n, S.DefinableMap C g ∧ ContinuousOn g C ∧
        BijOn g C (A ∩ Metric.closedBall a r) ∧ EqOn g id B ∧
        ∀ x ∈ C, dist (g x) a = dist x a := by
  let U : Set (Rn n) := univ
  let f (x : Rn n) := dist x a
  have hId : S.DefinableMap U (id : Rn n → Rn n) :=
    S.definableMap_coordinateEmbedding (Function.Embedding.refl (Fin n)) S.definable_univ
  have hDefF : S.DefinableMap U f :=
    S.definableMap_dist hId (S.definable_const U a S.definable_univ)
  have hBall : S.Definable (Metric.closedBall a 1) := by
    have hout := S.definable_lt_of_definableMaps (S.definable_const U (1 : ℝ) S.definable_univ) hDefF
    convert S.definable_compl hout using 1
    ext x
    change (dist x a ≤ 1) ↔ ¬ (x ∈ U ∧ 1 < dist x a)
    simp [U, not_lt]
  let X := A ∩ Metric.closedBall a 1
  have hX : S.Definable X := S.definable_inter hA hBall
  have hCompact : IsCompact X :=
    (isCompact_closedBall a 1).of_isClosed_subset (hClosed.inter Metric.isClosed_closedBall) inter_subset_right
  have hfa : a ∈ X := ⟨ha, Metric.mem_closedBall_self zero_le_one⟩
  have hf : S.DefinableMap X f := S.definable_restrict (subset_univ _) hX hDefF
  have hfc : ContinuousOn f X := (continuous_id.dist continuous_const).continuousOn
  have hScale (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Rn n) (_ : x ∈ X) :
      f (conePoint a t x) = t * f x := by
    simp [f, conePoint, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  obtain ⟨r, hr, hr1, g, hg, hgc, hBij, hAgree, hPreserve⟩ :=
    S.exists_definable_conicalSublevel hX hCompact hf hfc hfa (dist_self _)
      (fun _ _ => dist_nonneg) (fun _ _ h => dist_eq_zero.mp h) hScale
  have hB : {x ∈ X | f x = r} = A ∩ Metric.sphere a r := by
    ext x
    change (x ∈ A ∧ dist x a ≤ 1) ∧ dist x a = r ↔ x ∈ A ∧ dist x a = r
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hr1.le⟩, h.2⟩⟩
  have hQ : {x ∈ X | f x ≤ r} = A ∩ Metric.closedBall a r := by
    ext x
    change (x ∈ A ∧ dist x a ≤ 1) ∧ dist x a ≤ r ↔ x ∈ A ∧ dist x a ≤ r
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hr1.le⟩, h.2⟩⟩
  rw [hB] at hg hgc hBij hAgree hPreserve
  rw [hQ] at hBij
  exact ⟨r, hr, g, hg, hgc, hBij, hAgree, fun _ hx => hPreserve hx⟩

end LeanOMIN
