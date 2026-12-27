import Bellman.RightPilot.Arc24.PrefixContinuity
import Bellman.RightPilot.Arc24.PrefixPoints
import Bellman.RightPilot.Arc24.PrefixOrder

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Prefix
noncomputable section

theorem G_decreases : StrictAntiOn G Joined.interval := strict_decrease

private theorem start : 0 < G (207269/1000000) := by
  have h : (207269/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  rw [G,Joined.χ,Joined.r,Joined.of_left h]
  exact PrefixPoints.left_sign

private theorem finish : G (207270/1000000) < 0 := by
  have h : (207270/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  rw [G,Joined.χ,Joined.r,Joined.of_left h]
  exact PrefixPoints.right_sign

private theorem sub :
    Icc (207269/1000000:ℝ) (207270/1000000) ⊆ Joined.interval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

theorem event_exists : ∃! x, x ∈ Icc (207269/1000000:ℝ) (207270/1000000) ∧ G x = 0 :=
  G_unique_zero (by norm_num) sub (G_decreases.mono sub) start.le finish.le

/-- The q-to-J force has unit norm here. A change of global optimizer
is a separate assertion. -/
def event := event_exists.exists.choose

theorem event_spec : event ∈ Ioo (207269/1000000:ℝ) (207270/1000000) ∧ G event = 0 := by
  have h : event ∈ Icc (207269/1000000:ℝ) (207270/1000000) ∧ G event = 0 :=
    event_exists.exists.choose_spec
  refine ⟨⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩,h.2⟩
  · intro he
    exact start.ne' ((congrArg G he).trans h.2)
  · intro he
    exact finish.ne ((congrArg G he.symm).trans h.2)

theorem event_mem : event ∈ Joined.interval := sub (Ioo_subset_Icc_self event_spec.1)

theorem event_lt_contact : event < Continue25.Contact.threshold := by
  linarith only [event_spec.1.2,Continue25.Contact.threshold_spec.1.1]

theorem disk_iff {z : ℝ} (hz : z ∈ Joined.interval) :
    ‖force z (Joined.χ z) (Joined.r z)‖ ≤ 1 ↔ event ≤ z := by
  rw [← gap_le_iff]
  change G z ≤ 0 ↔ _
  rw [← event_spec.2]
  constructor
  · intro h
    exact le_of_not_gt (fun ht => not_le_of_gt (G_decreases hz event_mem ht) h)
  · exact G_decreases.antitoneOn event_mem hz

theorem unit_iff {z : ℝ} (hz : z ∈ Joined.interval) :
    ‖force z (Joined.χ z) (Joined.r z)‖ = 1 ↔ z = event := by
  have he : G z = 0 ↔ z = event :=
    ⟨fun h => G_decreases.injOn hz event_mem (h.trans event_spec.2.symm),
      fun h => h.symm ▸ event_spec.2⟩
  rw [← he,G,gap]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    nlinarith only [h,norm_nonneg (force z (Joined.χ z) (Joined.r z))]

end
end Bellman.RightPilot.Arc24.Prefix
