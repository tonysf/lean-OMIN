import LeanOMIN.Chapter5.LineFiberCoordinates
import Mathlib.Topology.Order.Monotone

open Set Function

namespace LeanOMIN

/-- An increasing mesh of real breakpoints is the image of its integer
indices under a definable order isomorphism of the line. -/
theorem OMinStructure.exists_lineOrderIso_of_breakpoints (S : OMinStructure) {k : ℕ}
    (cut : Fin k → ℝ) (hMono : StrictMono cut) :
    ∃ e : ℝ ≃o ℝ, S.DefinableMap (univ : Set ℝ) e ∧ S.DefinableMap (univ : Set ℝ) e.symm ∧
      ∀ i, e (i.val : ℝ) = cut i := by
  let B : Set (Rn 0) := univ
  have hB : S.Definable B := S.definable_univ
  let f (i : Fin k) (_ : Rn 0) := cut i
  obtain ⟨E, hAlign⟩ := LineFiberCoordinates.exists_aligning_cuts hB f
    (fun i => S.definable_const B (cut i) hB) (fun _ => continuousOn_const) (fun _ _ => hMono)
  let a : Rn 0 := 0
  have ha : a ∈ B := mem_univ _
  let e : ℝ ≃o ℝ :=
    { toEquiv := ⟨fun t => E.forward (a, t), fun t => E.inverse (a, t),
        E.left_inv a ha, E.right_inv a ha⟩
      map_rel_iff' := (E.strictMono_forward a ha).le_iff_le }
  have hId : S.DefinableMap (univ : Set ℝ) (id : ℝ → ℝ) := by
    simpa only [one_mul, add_zero, id_eq] using S.definableRealAffine 1 0
  have hPair : S.DefinableMap (univ : Set ℝ) (fun t => (a, t)) :=
    S.definableMap_prodMk (S.definable_const univ a S.definable_univ) hId
  have hMaps : MapsTo (fun t => (a, t)) (univ : Set ℝ) (lineCylinder B) :=
    fun _ _ => ⟨ha, mem_univ _⟩
  have hForward : S.DefinableMap (univ : Set ℝ) (fun t => E.forward (a, t)) :=
    S.definable_comp (f := fun t : ℝ => (a, t)) (g := E.forward) hPair E.definable_forward hMaps
  have hInverse : S.DefinableMap (univ : Set ℝ) (fun t => E.inverse (a, t)) :=
    S.definable_comp (f := fun t : ℝ => (a, t)) (g := E.inverse) hPair E.definable_inverse hMaps
  exact ⟨e, hForward, hInverse, fun i => hAlign i a ha⟩

end LeanOMIN
