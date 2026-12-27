import Bellman.RightPilot.Arc24.Left.Root
import Bellman.RightPilot.Arc24.Branch
import Bellman.RightPilot.Arc24.Junction

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Joined
open Arc25

noncomputable section

/-- The signed continuation, including the part beyond the contact event. -/
def interval : Set ℝ := Icc (207/1000) (1707/8000)

def selected (z : ℝ) : Vec :=
  if z ≤ 21/100 then Left.selected z else Band.selected z

theorem of_left {z : ℝ} (hz : z ∈ Left.interval) :
    selected z = Left.selected z := by
  exact if_pos hz.2

theorem of_right {z : ℝ} (hz : z ∈ Band.interval) :
    selected z = Band.selected z := by
  by_cases h : z ≤ 21/100
  · have he : z = 21/100 := le_antisymm h hz.1
    subst z
    simpa only [selected, if_pos le_rfl] using Left.at_junction
  · exact if_neg h

private theorem left_subset : Left.interval ⊆ interval := by
  intro z hz
  exact ⟨hz.1, hz.2.trans (by norm_num)⟩

private theorem right_subset : Band.interval ⊆ interval := by
  intro z hz
  exact ⟨(by norm_num : (207/1000:ℝ) ≤ 21/100) |>.trans hz.1, hz.2⟩

private theorem split {z : ℝ} (hz : z ∈ interval) :
    z ∈ Left.interval ∨ z ∈ Band.interval := by
  by_cases h : z ≤ 21/100
  · exact Or.inl ⟨hz.1,h⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge h),hz.2⟩

/-- Continuity on the closed joined interval, including the shared endpoint. -/
theorem continuous : ContinuousOn selected interval := by
  have hl : ContinuousOn selected Left.interval :=
    Left.continuous.congr (fun _ hz => of_left hz)
  have hr : ContinuousOn selected Band.interval :=
    Band.continuous.congr (fun _ hz => of_right hz)
  have he : Left.interval ∪ Band.interval = interval := by
    ext z
    exact ⟨fun hz => hz.elim (fun h => left_subset h) (fun h => right_subset h),
      split⟩
  rw [← he]
  exact ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc hl hr

/-- Both force residuals vanish on the selected branch, with auxiliary coordinate zero. -/
theorem forces {z : ℝ} (hz : z ∈ interval) :
    Equations.force z (selected z 0) (selected z 1) 0 = 0 ∧
    Equations.force z (selected z 0) (selected z 1) 1 = 0 ∧ selected z 2 = 0 := by
  rcases split hz with hl|hr
  · rw [of_left hl]
    exact Left.forces hl
  · rw [of_right hr]
    exact Band.forces hr

/-- At the force threshold, the right branch is the incoming S25 frame. -/
theorem at_threshold :
    selected Continue25.Contact.threshold =
      ![incomingAngle (Atlas.selected Continue25.Contact.threshold 0)
          (Atlas.selected Continue25.Contact.threshold 1),
        Atlas.selected Continue25.Contact.threshold 2, 0] := by
  rw [of_right Band.threshold_mem, Band.at_threshold]

end
end Bellman.RightPilot.Arc24.Joined
