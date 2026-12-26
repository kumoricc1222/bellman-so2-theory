import Bellman.RightPilot.Arc25.Contraction
import Bellman.RightPilot.Arc25.Secant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- The linear preconditioner associated with a real three by three matrix. -/
def preconditioner (Q : Matrix (Fin 3) (Fin 3) ℝ) : Vec →+ Vec where
  toFun := Q.mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

theorem preconditioner_injective (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Q.det ≠ 0) : Function.Injective (preconditioner Q) := by
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr h))

/-- The secant matrix of the Newton map is I − QJ. -/
theorem newton_secant (Q J : Matrix (Fin 3) (Fin 3) ℝ)
    (F : ℝ → Vec → Vec) (z : ℝ) (x y : Vec)
    (h : ∀ i, Secant x y (J i) (F z x i) (F z y i)) (i : Fin 3) :
    (newtonStep (preconditioner Q) F z x - newtonStep (preconditioner Q) F z y) i =
      ∑ j, ((if i = j then 1 else 0) - (Q * J) i j) * (x j-y j) := by
  have hh : ∀ k, F z x k - F z y k = ∑ j, J k j * (x j-y j) := h
  have hm : (F z x - F z y) = J.mulVec (x-y) := by
    funext k
    simpa only [Pi.sub_apply, Matrix.mulVec, dotProduct] using hh k
  have he : (newtonStep (preconditioner Q) F z x -
      newtonStep (preconditioner Q) F z y) =
        (1 - Q * J).mulVec (x-y) := by
    unfold newtonStep
    change (x - Q.mulVec (F z x)) - (y - Q.mulVec (F z y)) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hm,
      Matrix.mulVec_sub]
    abel
  rw [he]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.sub_apply]

/-- Change of the center step when the residual varies affinely in the parameter. -/
theorem center_drift (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (F : ℝ → Vec → Vec) (z z₀ : ℝ) (c d : Vec)
    (h : ∀ i, F z c i - F z₀ c i = d i * (z-z₀)) (i : Fin 3) :
    newtonStep (preconditioner Q) F z c i -
      newtonStep (preconditioner Q) F z₀ c i =
        -(∑ j, Q i j * d j) * (z-z₀) := by
  have hh : F z c - F z₀ c = (z-z₀) • d := by
    funext j
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z-z₀)] using h j
  have he : newtonStep (preconditioner Q) F z c -
      newtonStep (preconditioner Q) F z₀ c = - Q.mulVec ((z-z₀) • d) := by
    unfold newtonStep
    change (c - Q.mulVec (F z c)) - (c - Q.mulVec (F z₀ c)) = _
    rw [← hh, Matrix.mulVec_sub]
    abel
  have hi := congrFun he i
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul] at hi
  rw [hi]
  rw [neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

end
end Bellman.RightPilot.Arc25
