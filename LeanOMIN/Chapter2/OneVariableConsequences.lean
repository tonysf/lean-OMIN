import LeanOMIN.Chapter2.MonotonicitySubdivision
import LeanOMIN.Chapter2.EndpointLimits
import LeanOMIN.Chapter2.VectorEventuallyContinuous

open Set Filter TopologicalSpace Topology Function

namespace LeanOMIN

/-! ### Consequences of a continuous three-behavior subdivision -/

namespace RealSubdivision

/-- If a function is continuous on every gap of a subdivision, then it is continuous on some
nontrivial interval immediately to the right of the left endpoint.  This uses the first gap and
also covers a subdivision with no interior breakpoints. -/
theorem exists_continuousOn_Ioo_right_of_gapwise
    {f : ℝ → ℝ} {a b : ℝ} (D : RealSubdivision a b)
    (hcontinuous : ∀ i : Fin (D.n + 1), ContinuousOn f (D.gap i)) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) := by
  let i : Fin (D.n + 1) := 0
  let c : ℝ := D.point i.succ
  have hgap : D.gap i = Set.Ioo a c := by
    simp [i, c, RealSubdivision.gap, D.point_zero]
  have hac : a < c := Set.nonempty_Ioo.mp (hgap ▸ D.gap_nonempty i)
  refine ⟨c - a, sub_pos.mpr hac, ?_⟩
  rw [show a + (c - a) = c by ring]
  rw [← hgap]
  exact hcontinuous i

/-- A three-behavior subdivision supplies extended-real one-sided limits at both endpoints. -/
theorem exists_endpointLimits_EReal_of_gapOrderBehavior
    {f : ℝ → ℝ} {a b : ℝ} (D : RealSubdivision a b)
    (hbehavior : ∀ i : Fin (D.n + 1), D.GapOrderBehavior f i) :
    (∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L)) ∧
      ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  exact ⟨D.exists_limitAt_leftEndpoint_EReal hbehavior,
    D.exists_limitAt_rightEndpoint_EReal hbehavior⟩

end RealSubdivision

namespace OMinStructure

/-- A definable scalar map on a nontrivial open interval has extended-real one-sided limits at
both endpoints. -/
theorem endpointLimits_EReal_of_definableMap_Ioo
    (S : OMinStructure) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : S.DefinableMap (Set.Ioo a b) f) :
    (∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[>] a) (𝓝 L)) ∧
      ∃ L : EReal, Tendsto (fun x => (f x : EReal)) (𝓝[<] b) (𝓝 L) := by
  rcases exists_behaviorSubdivision (S := S) hab hf with ⟨D, hbehavior⟩
  exact D.exists_endpointLimits_EReal_of_gapOrderBehavior hbehavior

/-- A definable scalar map on a right ray is continuous on a nontrivial interval immediately to
the right of its endpoint. -/
theorem scalarEventuallyContinuous_of_definableMap_Ioi
    (S : OMinStructure) {a : ℝ} {f : ℝ → ℝ}
    (hf : S.DefinableMap (Set.Ioi a) f) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) := by
  have hab : a < a + 1 := by linarith
  have hfrestrict : S.DefinableMap (Set.Ioo a (a + 1)) f :=
    S.definable_restrict
      (by intro x hx; exact hx.1)
      (S.definableIoo a (a + 1)) hf
  rcases exists_monotonicitySubdivision (S := S) hab hfrestrict with
    ⟨D, hsubdivision⟩
  exact D.exists_continuousOn_Ioo_right_of_gapwise fun i => (hsubdivision i).1

/-- The finite-dimensional vector-valued eventual-continuity theorem, obtained by applying the
proved scalar theorem to every definable coordinate. -/
theorem vectorEventuallyContinuous_of_definableMap_Ioi
    (S : OMinStructure) {n : ℕ} {a : ℝ} {f : ℝ → Rn n}
    (hf : S.DefinableMap (Set.Ioi a) f) :
    ∃ ε > 0, ContinuousOn f (Set.Ioo a (a + ε)) := by
  exact S.vectorEventuallyContinuous_of_scalar
    (fun hg => S.scalarEventuallyContinuous_of_definableMap_Ioi hg) hf

end OMinStructure

end LeanOMIN
