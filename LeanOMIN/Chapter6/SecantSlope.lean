import LeanOMIN.Chapter2.GraphCell
import LeanOMIN.Chapter2.OneVariableConsequences
import LeanOMIN.Ominimal.RealField
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Topology

namespace LeanOMIN

/-- Pairs of distinct points where a secant slope can be evaluated. -/
def secantDomain (A : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≠ p.1}

namespace OMinStructure

theorem definableSecantDomain (S : OMinStructure) {A : Set ℝ}
    (hA : DefinableSetOf S.Definable A) : DefinableSetOf S.Definable (secantDomain A) := by
  have hProd : DefinableSetOf S.Definable (A ×ˢ A) := S.definable_prod hA hA
  have hNe : DefinableSetOf S.Definable {p : ℝ × ℝ | p.2 ≠ p.1} :=
    S.definable_compl (S.definable_eq_coordinates (1 : Fin 2) 0)
  have he : secantDomain A = (A ×ˢ A) ∩ {p : ℝ × ℝ | p.2 ≠ p.1} := by
    ext p
    exact and_assoc.symm
  rw [he]
  exact S.definable_inter hProd hNe

/-- The two-variable secant slope of a definable real function is definable. -/
theorem definableMap_secantSlope (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) :
    S.DefinableMap (secantDomain A) (fun p => slope f p.1 p.2) := by
  have hD := S.definableSecantDomain hA
  have hfst : S.DefinableMap (univ : Set (ℝ × ℝ)) Prod.fst := S.definableCoordinateEval (0 : Fin 2)
  have hsnd : S.DefinableMap (univ : Set (ℝ × ℝ)) Prod.snd := S.definableCoordinateEval (1 : Fin 2)
  have hfst' := S.definable_restrict (subset_univ (secantDomain A)) hD hfst
  have hsnd' := S.definable_restrict (subset_univ (secantDomain A)) hD hsnd
  have hfx := S.definable_comp hfst' hf (fun _ hp => hp.1)
  have hfy := S.definable_comp hsnd' hf (fun _ hp => hp.2.1)
  simpa only [slope_def_field, Function.comp_apply] using
    definableMap_div (definableMap_sub hfy hfx) (definableMap_sub hsnd' hfst')
      (fun p hp => sub_ne_zero.mpr hp.2.2)

/-- Fixing one of the points of a secant gives a definable function of the other point. -/
theorem definableMap_slope (S : OMinStructure) {A B : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f)
    (hB : DefinableSetOf S.Definable B) (hBA : B ⊆ A) (hx : x ∈ A) (hxB : x ∉ B) :
    S.DefinableMap B (slope f x) := by
  have hid : S.DefinableMap B (fun y : ℝ => y) :=
    S.definable_restrict (subset_univ B) hB (by
      simpa only [one_mul, add_zero] using S.definableRealAffine 1 0)
  have hmap : MapsTo (fun y => (x, y)) B (secantDomain A) := by
    intro y hy
    exact ⟨hx, hBA hy, fun h : y = x => hxB (h ▸ hy)⟩
  exact S.definable_comp (S.definableMap_prodMk (S.definable_const B x hB) hid)
    (S.definableMap_secantSlope hA hf) hmap

/-- At each interior point of a definable real function, both one-sided secant
limits exist in the extended real line. -/
theorem exists_oneSidedDerivatives_EReal (S : OMinStructure) {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hA : DefinableSetOf S.Definable A) (hf : S.DefinableMap A f) (hx : x ∈ interior A) :
    (∃ L : EReal, Tendsto (fun y => (slope f x y : EReal)) (𝓝[<] x) (𝓝 L)) ∧
      (∃ L : EReal, Tendsto (fun y => (slope f x y : EReal)) (𝓝[>] x) (𝓝 L)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [Real.ball_eq_Ioo] at hball
  have hleft := S.definableMap_slope hA hf (S.definableIoo (x - r) x)
    ((Ioo_subset_Ioo_right (lt_add_of_pos_right x hr).le).trans hball) (interior_subset hx)
    (fun h => (lt_irrefl x) h.2)
  have hright := S.definableMap_slope hA hf (S.definableIoo x (x + r))
    ((Ioo_subset_Ioo_left (sub_lt_self x hr).le).trans hball) (interior_subset hx)
    (fun h => (lt_irrefl x) h.1)
  exact ⟨(endpointLimits_EReal_of_definableMap_Ioo S (sub_lt_self x hr) hleft).2,
    (endpointLimits_EReal_of_definableMap_Ioo S (lt_add_of_pos_right x hr) hright).1⟩

end OMinStructure

end LeanOMIN
