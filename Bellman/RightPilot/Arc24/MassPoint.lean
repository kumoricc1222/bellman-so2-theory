import Bellman.RightPilot.Arc24.MassTerm
import Bellman.RightPilot.Arc24.Centered

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.MassCap
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

/-- At the common point the actual mass is very close to the first
fixed ceiling. The vanishing residuals allow a tighter evaluation. -/
theorem joint_check :
    (Centered.enclosure Left.joint term).any
      (fun J => decide (J.rational.hi ≤ 424807/200000)) = true := by decide +kernel

theorem joint_bound :
    term.eval (Band.arg (21/100)) ≤ 424807/200000 := by
  have hz : (21/100:ℝ) ∈ Band.interval := ⟨le_rfl,by norm_num⟩
  have hm := Band.localized Left.joint_checked (by decide +kernel) hz Left.joint_parameter
  have hx := (Cell.domain_coords Left.joint_parameter).mp hm
  have hf := (Equations.system_zero_iff _ _ _ _).mpr
    ⟨(Band.forces hz).1,(Band.forces hz).2.1,(rfl : (0:ℝ) = 0)⟩
  have hh := joint_check
  cases he : Centered.enclosure Left.joint term with
  | none => simp [he] at hh
  | some J =>
    have h : J.rational.hi ≤ 424807/200000 := by simpa [he] using hh
    have he' := Centered.sound he Left.joint_parameter hx.2.1 hx.2.2.1 hf
    apply le_trans he'.2
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    exact hu

theorem price {z : ℝ} (hz : z ∈ Band.interval) :
    Joined.mass z ≤ 424807/200000 := by
  have hj : z ∈ Joined.interval := ⟨(by norm_num : (207/1000:ℝ) ≤ 21/100).trans hz.1,hz.2⟩
  have h := term_upper hj
  rw [Joined.χ,Joined.r,Joined.of_right hz] at h
  exact h.trans ((Band.decreasing_sound right_checked).antitoneOn
    (show (21/100:ℝ) ∈ Band.interval from ⟨le_rfl,by norm_num⟩) hz hz.1 |>.trans joint_bound)

end Bellman.RightPilot.Arc24.MassCap
