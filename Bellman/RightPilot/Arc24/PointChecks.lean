import Bellman.RightPilot.Arc24.Localized

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

def leftPoint : Cell :=
  ⟨⟨21301490000000,21301490000000⟩, ⟨30900269203745,30900275203745⟩,
    ⟨16088989510003,16088991510003⟩, ⟨0,0⟩⟩

def rightPoint : Cell :=
  ⟨⟨21301505000000,21301505000000⟩, ⟨30900312078537,30900318078537⟩,
    ⟨16088965549462,16088967549462⟩, ⟨0,0⟩⟩

theorem certifyLeft :
    Box.check Equations.residual leftPoint preconditioner = some true ∧
    nested leftPoint = true ∧ posOn leftPoint Length.numerator = true := by decide +kernel

theorem certifyRight :
    Box.check Equations.residual rightPoint preconditioner = some true ∧
    nested rightPoint = true ∧ posOn rightPoint (.neg Length.numerator) = true := by decide +kernel

theorem left_sign : 0 < numerator (2130149/10000000) := by
  have h : (2130149/10000000:ℝ) ∈ interval := by norm_num [interval,mem_Icc]
  have ht : leftPoint.Z.Contains (2130149/10000000:ℝ) := by
    norm_num [GridInterval.contains_iff,leftPoint,GridInterval.scale]
  have hx := localized certifyLeft.1 certifyLeft.2.1 h ht
  simpa only [arg,Length.numerator_eval,numerator] using posOn_sound certifyLeft.2.2 h ht hx

theorem right_sign : numerator (21301505/100000000) < 0 := by
  have h : (21301505/100000000:ℝ) ∈ interval := by norm_num [interval,mem_Icc]
  have ht : rightPoint.Z.Contains (21301505/100000000:ℝ) := by
    norm_num [GridInterval.contains_iff,rightPoint,GridInterval.scale]
  have hx := localized certifyRight.1 certifyRight.2.1 h ht
  have hp := posOn_sound certifyRight.2.2 h ht hx
  change 0 < -(Length.numerator.eval _) at hp
  simpa only [arg,Length.numerator_eval,numerator,neg_pos] using hp

end Bellman.RightPilot.Arc24.Band
