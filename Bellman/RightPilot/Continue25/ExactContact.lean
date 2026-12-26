import Bellman.RightPilot.Continue25.ExactEdge
import Bellman.RightPilot.Continue25.ContactEquality
import Bellman.RightPilot.Continue25.ContactGates

open Set Bellman.SO2
namespace Bellman.RightPilot
open Arc25.Atlas
namespace Continue25.Contact
open Arc25 Arc25.Gap

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem sign_band : (Atlas.cells.all fun c =>
    decide (c.Z.rational.hi < 213/1000 ∨ 1707/8000 < c.Z.rational.lo) ||
      remainingCheck c) = true := by
  decide +kernel

theorem endpoint {z : ℝ} (hz : z ∈ band) (lo : threshold ≤ z) :
    ‖qProfile (P z) (t z) (r z) (s z)‖ ≤ 1 :=
  (disk_iff hz).mpr lo

theorem realizes {z : ℝ} (lo : threshold ≤ z) (hi : z < 1707/8000) :
    Solves z (arcPath z) (arcLength z) := by
  have lo' := threshold_spec.1.1.le.trans lo
  have h0 : 21/100 ≤ z := by linarith only [lo']
  have h1 : z ≤ 119/500 := by linarith only [hi]
  have h2 : z ≤ 237/1000 := by linarith only [hi]
  obtain ⟨hp,hprice⟩ := first_gates lo' hi
  have hm : ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ (arcMass z) w := by
    intro σ hs
    obtain ⟨i,hw⟩ := sweep_valid_sum h0 h2 hs.1 hs.2 hprice
    exact ⟨_,hw⟩
  obtain ⟨⟨c,hc,hx⟩,_⟩ := selected_spec (by linarith only [lo']) h1
  have hg := List.all_eq_true.mp Atlas.checked c hc
  simp only [Cell.check,Cell.basic,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hs := List.all_eq_true.mp sign_band c hc
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with (h|h)|hs
  · have hu : (c.Z.rational.hi:ℝ) < ((213/1000:ℚ):ℝ) := by exact_mod_cast h
    push_cast at hu
    exfalso
    linarith only [hx.1.2,hu,lo']
  · have hl : ((1707/8000:ℚ):ℝ) < (c.Z.rational.lo:ℝ) := by exact_mod_cast h
    push_cast at hl
    exfalso
    linarith only [hx.1.1,hl,hi]
  obtain ⟨⟨a,b,d,e⟩,disk⟩ :=
    profiles_from_endpoint h0 h1 hx hg.1.2 (endpoint ⟨lo',hi.le⟩ lo) hs
  obtain ⟨hr,hc,_,he⟩ := selected_upper (by linarith only [lo'] : 87/500 ≤ z) h1
  exact solves h0 h2 hp (direct h0 h1 ⟨a,b,d,e⟩ disk) hm _ hr hc he

theorem optimal_arc {z : ℝ} (lo : threshold ≤ z) (hi : z ≤ crossing) :
    Solves z (arcPath z) (arcLength z) := by
  rcases lt_or_ge z (1707/8000) with h|h
  · exact realizes lo h
  · exact arc_to_crossing h hi

end Continue25.Contact

/-- Exact solution from the terminal-force event to the isosceles endpoint. -/
theorem solution_from_contact {z : ℝ} (lo : Continue25.Contact.threshold ≤ z)
    (hi : z ≤ 1/2) : Solves z (solution25 z).1 (solution25 z).2 := by
  rcases le_total z crossing with h|h
  · simpa only [solution25, if_pos h] using Continue25.Contact.optimal_arc lo h
  · exact solution_from_237_1000 (by linarith only [h,crossing_spec.1.1]) hi

end Bellman.RightPilot
