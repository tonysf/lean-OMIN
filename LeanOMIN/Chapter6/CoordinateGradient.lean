import LeanOMIN.Chapter6.ContinuousPartials
import Mathlib.Data.Matrix.Mul

namespace LeanOMIN

/-- In the usual coordinates, the scalar differential acts by the Euclidean dot product. -/
theorem coordinateLinearMap_eq_dotProduct {n : ℕ} (a x : Rn n) :
    coordinateLinearMap a x = dotProduct a x := by
  rw [coordinateLinearMap_apply]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The coordinate coefficients of the Fréchet derivative of a scalar function. -/
noncomputable def coordinateGradient {n : ℕ} (f : Rn n → ℝ) (x : Rn n) : Rn n :=
  fun i => fderiv ℝ f x (Pi.single i (1 : ℝ))

theorem coordinateLinearMap_coordinateGradient {n : ℕ} (f : Rn n → ℝ) (x : Rn n) :
    coordinateLinearMap (coordinateGradient f x) = fderiv ℝ f x :=
  coordinateLinearMap_reconstruct _

end LeanOMIN
