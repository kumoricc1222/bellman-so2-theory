import Bellman.RightPilot.Arc25.InitialGrowth
import Bellman.RightPilot.Arc25.ThirdContinuity
import Bellman.RightPilot.Arc25.StrictTail
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set
namespace Bellman.RightPilot.Arc25

/-- A continuous, strictly increasing segment with opposite endpoint signs
has exactly one zero, lying in its interior. -/
theorem unique_zero_between {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! c, c ∈ Ioo a b ∧ f c = 0 := by
  obtain ⟨c,hc,hc'⟩ := intermediate_value_Icc hab hf ⟨ha.le,hb.le⟩
  have hc0 : f c = 0 := hc'
  have hc1 : a < c := hc.1.lt_of_ne (by
    intro h
    subst c
    linarith only [ha, hc0])
  have hc2 : c < b := hc.2.lt_of_ne (by
    intro h
    subst c
    linarith only [hb, hc0])
  refine ⟨c,⟨⟨hc1,hc2⟩,hc0⟩,?_⟩
  intro d hd
  exact hm.injOn (Ioo_subset_Icc_self hd.1) hc (hd.2.trans hc0.symm)

/-- The signs on both sides of the selected zero follow from strict
monotonicity on the interval. -/
theorem signs_at_unique_zero {f : ℝ → ℝ} {a b c : ℝ}
    (hm : StrictMonoOn f (Icc a b)) (hc : c ∈ Icc a b) (h0 : f c = 0) :
    (∀ x ∈ Icc a b, x < c → f x < 0) ∧
    (∀ x ∈ Icc a b, c ≤ x → 0 ≤ f x) := by
  constructor
  · intro x hx hxc
    simpa only [h0] using hm hx hc hxc
  · intro x hx hcx
    simpa only [h0] using hm.monotoneOn hc hx hcx

/-- A positive interior test point suffices for a positive right endpoint. -/
theorem unique_zero_of_interior_positive {f : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) (ha : f a < 0) (hp : 0 < f m) :
    ∃! c, c ∈ Ioo a b ∧ f c = 0 := by
  have hb : 0 < f b := hp.trans_le (hm.monotoneOn ⟨ham,hmb⟩ ⟨ham.trans hmb,le_rfl⟩ hmb)
  exact unique_zero_between (ham.trans hmb) hf hm ha hb

/-- Extend the nonnegative side of the transition using a separate tail
certificate, then apply any construction whose sole remaining condition is
nonnegativity. -/
theorem transition_with_tail {f : ℝ → ℝ} {a b d c : ℝ}
    (hm : StrictMonoOn f (Icc a b))
    (hc : c ∈ Ioo a b) (h0 : f c = 0)
    (ht : ∀ x ∈ Icc b d, 0 ≤ f x)
    {P : ℝ → Prop} (hp : ∀ x ∈ Icc a d, 0 ≤ f x → P x) :
    (∀ x ∈ Icc a d, x < c → f x < 0) ∧
    (∀ x ∈ Icc c d, 0 ≤ f x ∧ P x) := by
  obtain ⟨hn,hp'⟩ := signs_at_unique_zero hm (Ioo_subset_Icc_self hc) h0
  constructor
  · intro x hx hxc
    exact hn x ⟨hx.1,hxc.le.trans hc.2.le⟩ hxc
  · intro x hx
    have hax := hc.1.le.trans hx.1
    have hfx : 0 ≤ f x := by
      rcases le_total x b with h | h
      · exact hp' x ⟨hax,h⟩ hx.1
      · exact ht x ⟨h,hx.2⟩
    exact ⟨hfx,hp x ⟨hax,hx.2⟩ hfx⟩

end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25.Atlas

open Bellman.SO2
open scoped ENNReal

private theorem leg3_cont : ContinuousOn leg3 (Icc (1709/10000 : ℝ) (174025/1000000)) :=
  third_continuous.mono (Icc_subset_Icc le_rfl (by norm_num))

theorem leg3_zero_in_initial (ha : leg3 (1709/10000) < 0) (hb : 0 < leg3 (171/1000)) :
    ∃! c, c ∈ Ioo (1709/10000 : ℝ) (174025/1000000) ∧ leg3 c = 0 :=
  unique_zero_of_interior_positive (by norm_num : (1709/10000 : ℝ) ≤ 171/1000)
    (by norm_num : (171/1000 : ℝ) ≤ 174025/1000000) leg3_cont leg3_strict ha hb

private theorem leg3_after_initial {z : ℝ} (hz : 174025/1000000 ≤ z)
    (hi : z ≤ 119/500) : 0 < leg3 z :=
  third_tail_pos (by linarith only [hz]) hi

/-- Uniqueness holds on the full certified parameter interval. -/
theorem unique_leg3_zero (ha : leg3 (1709/10000) < 0) (hb : 0 < leg3 (171/1000)) :
    ∃! c, c ∈ Icc (1709/10000 : ℝ) (119/500) ∧ leg3 c = 0 := by
  obtain ⟨c,⟨hc,h0⟩,hu⟩ := leg3_zero_in_initial ha hb
  refine ⟨c,⟨⟨hc.1.le, by linarith only [hc.2]⟩,h0⟩,?_⟩
  intro z hz
  by_cases h : z < 174025/1000000
  · have hza : 1709/10000 < z := by
      rcases hz.1.1.eq_or_lt with he | he
      · rw [← he] at hz
        linarith only [ha,hz.2]
      · exact he
    exact hu z ⟨⟨hza,h⟩,hz.2⟩
  · have := leg3_after_initial (le_of_not_gt h) hz.1.2
    linarith only [this,hz.2]

/-- At and above the transition the selected curve is feasible and its
length is exactly the candidate expression, including the zero segment. -/
theorem selected_upper_from_zero {c : ℝ}
    (hc : c ∈ Ioo (1709/10000 : ℝ) (174025/1000000)) (h0 : leg3 c = 0)
    {z : ℝ} (hz : c ≤ z) (hi : z ≤ 119/500) :
    Rectifiable (arcPath z) ∧ EscapesAt z (arcPath z) ∧
      length (arcPath z) = ENNReal.ofReal (arcLength z) ∧
      (length (arcPath z)).toReal = arcLength z := by
  have hlo : 1709/10000 ≤ z := hc.1.le.trans hz
  have ht : 0 ≤ leg3 z := by
    by_cases h : z ≤ 174025/1000000
    · have hm := leg3_strict.monotoneOn (Ioo_subset_Icc_self hc) ⟨hlo,h⟩ hz
      linarith only [hm,h0]
    · exact (leg3_after_initial (le_of_lt (lt_of_not_ge h)) hi).le
  obtain ⟨d,hd,hz'⟩ := covers hlo hi
  exact upper hd (selected_mem hd hz').1 (selected_mem hd hz').2 ht

/-- Before the zero the signed third segment is strictly negative. -/
theorem leg3_negative_before {c z : ℝ}
    (hc : c ∈ Ioo (1709/10000 : ℝ) (174025/1000000)) (h0 : leg3 c = 0)
    (hz : 1709/10000 ≤ z) (hzc : z < c) : leg3 z < 0 :=
  (signs_at_unique_zero leg3_strict (Ioo_subset_Icc_self hc) h0).1 z
    ⟨hz,hzc.le.trans hc.2.le⟩ hzc

end Bellman.RightPilot.Arc25.Atlas
