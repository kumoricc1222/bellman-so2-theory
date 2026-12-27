import Bellman.RightPilot.Arc24.Prefix
import Bellman.RightPilot.Arc24.Candidate

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Prefix

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem left_checked : Left.decreasing term = some true := by decide +kernel
theorem right_checked : Band.decreasing term = some true := by decide +kernel

private theorem left_eq {z : ℝ} (hz : z ∈ Left.interval) :
    gap z (Joined.χ z) (Joined.r z) = term.eval (Left.arg z) := by
  obtain ⟨hs,hr⟩ := Left.ranges hz
  rw [Joined.χ,Joined.r,Joined.of_left hz,Left.arg,term_eval hs hr]

private theorem right_eq {z : ℝ} (hz : z ∈ Band.interval) :
    gap z (Joined.χ z) (Joined.r z) = term.eval (Band.arg z) := by
  obtain ⟨hs,hr⟩ := Band.ranges hz
  rw [Joined.χ,Joined.r,Joined.of_right hz,Band.arg,term_eval hs hr]

/-- The two force charts meet at 21/100. The secant determinant on
each chart compares arbitrary pairs, including either endpoint. -/
theorem strict_decrease :
    StrictAntiOn (fun z => gap z (Joined.χ z) (Joined.r z)) Joined.interval := by
  have hl : StrictAntiOn (fun z => gap z (Joined.χ z) (Joined.r z)) Left.interval := by
    intro x hx y hy h
    dsimp only
    rw [left_eq hx,left_eq hy]
    exact Left.decreasing_sound left_checked hx hy h
  have hr : StrictAntiOn (fun z => gap z (Joined.χ z) (Joined.r z)) Band.interval := by
    intro x hx y hy h
    dsimp only
    rw [right_eq hx,right_eq hy]
    exact Band.decreasing_sound right_checked hx hy h
  intro x hx y hy h
  by_cases h₁ : y ≤ 21/100
  · exact hl ⟨hx.1,h.le.trans h₁⟩ ⟨hx.1.trans h.le,h₁⟩ h
  by_cases h₂ : 21/100 ≤ x
  · exact hr ⟨h₂,hx.2⟩ ⟨h₂.trans h.le,hy.2⟩ h
  have hl' := lt_of_not_ge h₂
  have hr' := lt_of_not_ge h₁
  exact (hr ⟨le_rfl,by norm_num⟩ ⟨hr'.le,hy.2⟩ hr').trans
    (hl ⟨hx.1,hl'.le⟩ ⟨by norm_num,le_rfl⟩ hl')

end Bellman.RightPilot.Arc24.Prefix
