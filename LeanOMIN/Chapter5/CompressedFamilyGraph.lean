import LeanOMIN.Chapter5.ProjectedFamilyMap
import LeanOMIN.Chapter5.UnitCubeCoordinates

open Set Function

namespace LeanOMIN

namespace DefinableFamilyMap

variable {S : OMinStructure} {m n : ℕ} {X : Set (Rn m × Rn n)}

/-- Graph coordinates with the value first and both blocks compressed. -/
noncomputable def compressedGraphMap (f : DefinableFamilyMap S X (FullLineFamily m))
    (p : Rn m × Rn n) : Rn m × Rn (1 + n) :=
  (p.1, Fin.append ((S.compressionHomeomorph 1).forward (f.toFun p))
    ((S.compressionHomeomorph n).forward p.2))

/-- A continuous family is homeomorphic to its compressed graph, preserving
the parameter and making the compressed function its first fiber coordinate. -/
noncomputable def compressedGraphHomeomorph (f : DefinableFamilyMap S X (FullLineFamily m))
    (hf : ContinuousOn f.toFun X) : DefinableHomeomorph S X (f.compressedGraphMap '' X) := by
  let c₁ := S.compressionHomeomorph 1
  let c₂ := S.compressionHomeomorph n
  let G := f.compressedGraphMap '' X
  let inv (q : Rn m × Rn (1 + n)) := (q.1, c₂.inverse (splitAtEquiv 1 n q.2).2)
  have hBase := S.definable_restrict (subset_univ X) f.definable_domain (S.definableMap_prod_fst (Rn m) (Rn n))
  have hFiber := S.definable_restrict (subset_univ X) f.definable_domain (S.definableMap_prod_snd (Rn m) (Rn n))
  have hV : S.DefinableMap X (fun p => c₁.forward (f.toFun p)) :=
    S.definable_comp (g := c₁.forward) f.definable_toFun c₁.definable_forward (mapsTo_univ _ _)
  have hX : S.DefinableMap X (fun p => c₂.forward p.2) :=
    S.definable_comp (g := c₂.forward) hFiber c₂.definable_forward (mapsTo_univ _ _)
  have hApp : S.DefinableMap X (fun p => Fin.append (c₁.forward (f.toFun p)) (c₂.forward p.2)) := by
    apply S.definableMap_of_coordinateRn f.definable_domain
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [Fin.append_left] using S.definableMap_coordinate hV i
    · simpa only [Fin.append_right] using S.definableMap_coordinate hX i
  have hF : S.DefinableMap X f.compressedGraphMap := S.definableMap_prodMk hBase hApp
  have hG : DefinableSetOf S.Definable G := S.definable_image hF
  have hSnd : S.DefinableMap G (fun q => (splitAtEquiv 1 n q.2).2) := S.definable_comp
    (f := Prod.snd) (g := fun w : Rn (1 + n) => w ∘ Fin.natAddEmb 1)
    (S.definable_restrict (subset_univ G) hG (S.definableMap_prod_snd (Rn m) (Rn (1 + n))))
    (S.definableMap_coordinateEmbedding (Fin.natAddEmb 1) S.definable_univ) (mapsTo_univ _ _)
  have hMap : MapsTo (fun q => (splitAtEquiv 1 n q.2).2) G (openUnitCube n) := by
    rintro _ ⟨p, hp, rfl⟩
    change (splitAtEquiv 1 n (Fin.append (c₁.forward (f.toFun p)) (c₂.forward p.2))).2 ∈ openUnitCube n
    rw [← splitAtEquiv_symm_apply, Equiv.apply_symm_apply]
    exact c₂.maps_forward (mem_univ p.2)
  have hInv : S.DefinableMap G inv := S.definableMap_prodMk
    (S.definable_restrict (subset_univ G) hG (S.definableMap_prod_fst (Rn m) (Rn (1 + n))))
    (S.definable_comp hSnd c₂.definable_inverse hMap)
  have hLeft (p : Rn m × Rn n) : inv (f.compressedGraphMap p) = p := by
    apply Prod.ext
    · rfl
    · change c₂.inverse (splitAtEquiv 1 n (Fin.append (c₁.forward (f.toFun p)) (c₂.forward p.2))).2 = p.2
      rw [← splitAtEquiv_symm_apply, Equiv.apply_symm_apply, c₂.invOn.1 (mem_univ p.2)]
  refine ⟨f.compressedGraphMap, inv, fun _ hp => mem_image_of_mem _ hp, ?_, ?_, hF, hInv, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rwa [hLeft p]
  · exact ⟨fun p _ => hLeft p, by rintro _ ⟨p, _, rfl⟩; rw [hLeft p]⟩
  · have h₁ := c₁.continuous_forward.comp hf (mapsTo_univ _ _)
    have h₂ := c₂.continuous_forward.comp (continuous_snd.continuousOn : ContinuousOn Prod.snd X)
      (mapsTo_univ _ _)
    exact continuous_fst.continuousOn.prodMk ((Fin.continuous_append 1 n).continuousOn.comp
      (h₁.prodMk h₂) (mapsTo_univ _ _))
  · have hTail : Continuous (fun q : Rn m × Rn (1 + n) => (splitAtEquiv 1 n q.2).2) :=
      continuous_snd.comp ((Fin.appendHomeomorph (X := ℝ) 1 n).symm.continuous.comp continuous_snd)
    exact continuous_fst.continuousOn.prodMk (c₂.continuous_inverse.comp hTail.continuousOn hMap)

@[simp] theorem compressedGraphHomeomorph_fst (f : DefinableFamilyMap S X (FullLineFamily m))
    (hf : ContinuousOn f.toFun X) (p : Rn m × Rn n) : ((f.compressedGraphHomeomorph hf).forward p).1 = p.1 :=
  rfl

@[simp] theorem firstCoordinate_compressedGraphMap (f : DefinableFamilyMap S X (FullLineFamily m))
    (p : Rn m × Rn n) :
    (splitAtEquiv 1 n (f.compressedGraphMap p).2).1 = (S.compressionHomeomorph 1).forward (f.toFun p) := by
  rw [compressedGraphMap, ← splitAtEquiv_symm_apply, Equiv.apply_symm_apply]

theorem compressedGraphMap_mem_openUnitCube (f : DefinableFamilyMap S X (FullLineFamily m))
    (p : Rn m × Rn n) : (f.compressedGraphMap p).2 ∈ openUnitCube (1 + n) := by
  rw [mem_openUnitCube_iff]
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · change Fin.append ((S.compressionHomeomorph 1).forward (f.toFun p))
      ((S.compressionHomeomorph n).forward p.2) (Fin.castAdd n i) ∈ Ioo (-1 : ℝ) 1
    rw [Fin.append_left]
    exact mem_openUnitCube_iff.mp ((S.compressionHomeomorph 1).maps_forward (mem_univ (f.toFun p))) i
  · change Fin.append ((S.compressionHomeomorph 1).forward (f.toFun p))
      ((S.compressionHomeomorph n).forward p.2) (Fin.natAdd 1 i) ∈ Ioo (-1 : ℝ) 1
    rw [Fin.append_right]
    exact mem_openUnitCube_iff.mp ((S.compressionHomeomorph n).maps_forward (mem_univ p.2)) i

end DefinableFamilyMap

end LeanOMIN
