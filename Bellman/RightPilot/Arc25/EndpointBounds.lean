import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Arc25.PointBoxes
import Bellman.RightPilot.Arc25.Comparison

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas
open Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def price (c : Cell) (lower : Bool) :=
  enclose lower ![c.Z,c.P,c.Q,c.R]

private theorem price_mem {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) {lower : Bool} {J : GridInterval}
    (hj : price c lower = some J) : J.Contains ((estimate lower).eval ![z,p,q,r]) := by
  refine enclose_sound (B := ![c.Z,c.P,c.Q,c.R]) ?_ hj
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem point_selected {c : Cell} {z : ℝ} (hu : c.UniqueRoot)
    (hz : c.Z.Contains z) (h : nested c.Z cell140.Z ∧ nested c.P cell140.P ∧
      nested c.Q cell140.Q ∧ nested c.R cell140.R) :
    c.Contains z (selected z 0) (selected z 1) (selected z 2) := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := hu z hz
  have hc : cell140 ∈ cells := by
    exact List.mem_iff_getElem.mpr ⟨140, by decide, rfl⟩
  have e : selected z = x := selected_eq ⟨⟨cell140,hc,point_in_parent h hx⟩,hr⟩
  rw [e]
  exact hx

private theorem angle_mem {c : Cell} {z p q r : ℝ} (ha : c.admissible)
    (h : c.Contains z p q r) : r ∈ Set.Icc (0:ℝ) 1 := by
  exact (ha.range (x := ![p,q,r]) h.1 ((Cell.domain_coords h.1).mpr h)).2

theorem arc_left : arcLength (2377/10000) < 89273/100000 := by
  have hz : leftPoint.Z.Contains (2377/10000 : ℝ) := by
    rw [GridInterval.contains_iff]
    norm_num [leftPoint, GridInterval.scale]
  have hx := point_selected leftRoot hz (by decide +kernel)
  have ht := (sandwich (p := selected (2377/10000) 0) (q := selected (2377/10000) 1)
    (by norm_num : (2377/10000:ℝ) ∈ Set.Ioo (0:ℝ) (1/2))
    (angle_mem (by decide +kernel : leftPoint.admissible) hx)).2
  have hp : (price leftPoint false).any (fun j => decide (j.rational.hi < 89273/100000)) = true :=
    by decide +kernel
  cases h : price leftPoint false with
  | none => simp [h] at hp
  | some j =>
    simp only [h,Option.any_some,decide_eq_true_eq] at hp
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hp
    push_cast at hcast
    exact ht.trans_lt ((price_mem hx h).2.trans_lt hcast)

theorem arc_right : 8929/10000 < arcLength (119/500) := by
  have hz : rightPoint.Z.Contains (119/500 : ℝ) := by
    rw [GridInterval.contains_iff]
    norm_num [rightPoint, GridInterval.scale]
  have hx := point_selected rightRoot hz (by decide +kernel)
  have ht := (sandwich (p := selected (119/500) 0) (q := selected (119/500) 1)
    (by norm_num : (119/500:ℝ) ∈ Set.Ioo (0:ℝ) (1/2))
    (angle_mem (by decide +kernel : rightPoint.admissible) hx)).1
  have hp : (price rightPoint true).any (fun j => decide (8929/10000 < j.rational.lo)) = true :=
    by decide +kernel
  cases h : price rightPoint true with
  | none => simp [h] at hp
  | some j =>
    simp only [h,Option.any_some,decide_eq_true_eq] at hp
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hp
    push_cast at hcast
    exact (hcast.trans_le (price_mem hx h).1).trans_le ht

end Bellman.RightPilot.Arc25.Atlas
