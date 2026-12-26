import Bellman.RightPilot.Arc25.ThirdExpression
import Bellman.RightPilot.Arc25.Speed
import Bellman.RightPilot.Arc25.Data0
import Bellman.RightPilot.Arc25.RootSlope

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
open Comparison RootSlope

/-- Subtract a fixed linear combination of the zero residuals before
interval evaluation. This cancels most of the dependence on the root
coordinates without assuming any differentiability. -/
def tilted : Formula :=
  .sub (.sub (.sub thirdForm (.mul (.lit (-23/100)) (residual 0)))
    (.mul (.lit (51/100)) (residual 1))) (.mul (.lit (49/100)) (residual 2))

theorem tilted_eval {z : ℝ} {x : Vec} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : x 2 ∈ Icc (0:ℝ) 1) (he : system z x = 0) :
    tilted.eval ![z,x 0,x 1,x 2] = third z (x 0) (x 1) (x 2) := by
  have eq (i : Fin 3) : scalarF z (x 0) (x 1) (x 2) i = 0 := congrFun he i
  simp only [tilted, Formula.eval, residual_eval,eq,mul_zero,sub_zero,thirdForm_eval hz hr]

def rises (c : Cell) := (speed c tilted).any fun b => decide (1 ≤ b.rational.lo)

theorem third_increase {c : Cell} {Q : Cell.Preconditioner}
    (ha : c.admissible) (hc : slopeCheck c Q = some true) (ht : rises c = true)
    {z w : ℝ} {x y : Vec} (h : z < w)
    (hx : c.Contains z (x 0) (x 1) (x 2)) (hy : c.Contains w (y 0) (y 1) (y 2))
    (rx : Root z (x 0) (x 1) (x 2)) (ry : Root w (y 0) (y 1) (y 2)) :
    w-z ≤ third w (y 0) (y 1) (y 2) - third z (x 0) (x 1) (x 2) := by
  have dx : x ∈ c.domain := (Cell.domain_coords hx.1).mpr hx
  have dy : y ∈ c.domain := (Cell.domain_coords hy.1).mpr hy
  obtain ⟨a,b⟩ := ha.range hx.1 dx
  obtain ⟨e,f⟩ := ha.range hy.1 dy
  have sx : system z x = 0 := (scalar_iff a b).mpr rx
  have sy : system w y = 0 := (scalar_iff e f).mpr ry
  have hxy := same_cell hc hy.1 hx.1 dy dx sy sx
  have h₀ : |y 0-x 0| ≤ ((1:ℚ):ℝ)*|w-z| := hxy 0
  have h₁ : |y 1-x 1| ≤ ((2:ℚ):ℝ)*|w-z| := hxy 1
  have h₂ : |y 2-x 2| ≤ ((17/5:ℚ):ℝ)*|w-z| := hxy 2
  have hp := sub_pos.mpr h
  norm_num [abs_of_pos hp] at h₀ h₁ h₂
  unfold rises at ht
  cases hj : speed c tilted with
  | none => simp [hj] at ht
  | some J =>
    simp only [hj,Option.any_some,decide_eq_true_eq] at ht
    have hu := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hu
    have hv := speed_sound h hx hy h₀ h₁ h₂ hj
    rw [tilted_eval e f sy,tilted_eval a b sx] at hv
    simpa only [one_mul] using (le_div_iff₀ hp).mp (hu.trans hv.1)

end Bellman.RightPilot.Arc25
