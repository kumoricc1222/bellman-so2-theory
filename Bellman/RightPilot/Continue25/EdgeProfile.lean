import Bellman.RightPilot.Continue25.TerminalBox
import Bellman.RightPilot.Continue25.SignProfile
import Bellman.RightPilot.Continue25.Profiles
import Bellman.RightPilot.Continue25.Edge91

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25 Arc25.Gap

def remainingCheck (c : Cell) : Bool :=
  signCheck c && decide (c.P.rational.hi ≤ -7/10 ∧
    -(1/4:ℚ) ≤ c.Q.rational.lo ∧ c.Q.rational.hi ≤ 1/4)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked_remaining : (Atlas.cells.all fun c =>
    decide (c.Z.rational.hi ≤ 8541/40000) || remainingCheck c) = true := by
  decide +kernel

theorem edge_checked : terminalCheck edgeCell = true ∧ remainingCheck edgeCell = true :=
  ⟨by decide +kernel, by decide +kernel⟩

open private before_bound from Bellman.RightPilot.Continue25.Profiles in
theorem profiles_from_endpoint {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    {c : Cell} (hx : c.Contains z (Atlas.selected z 0) (Atlas.selected z 1) (r z))
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (h : ‖qProfile (P z) (t z) (r z) (s z)‖ ≤ 1) (hk : remainingCheck c = true) :
    (0 ≤ kap z ∧ 0 ≤ lam z ∧ 0 ≤ nv z ∧ 0 ≤ et z) ∧ Bounds z := by
  simp only [remainingCheck,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨hsg,hp,hq,hq'⟩ := hk
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [lo],by linarith only [hi]⟩
  have rr := radius21 lo hi
  have hr : r z ∈ Icc (0:ℝ) 1 := by
    unfold gamma25 at rr
    constructor <;> linarith only [rr.1,rr.2]
  obtain ⟨ha,⟨h1,_,h2,h3,h4⟩,hh⟩ := sign_profiles hx hz hr hg hsg h
  refine ⟨⟨h1,h2,h3,h4⟩,continuation_disk lo hi ha ?_ hh⟩
  have hp' : (c.P.rational.hi:ℝ) ≤ ((-7/10:ℚ):ℝ) := by exact_mod_cast hp
  have hq0 : ((-(1/4):ℚ):ℝ) ≤ (c.Q.rational.lo:ℝ) := by exact_mod_cast hq
  have hq1 : (c.Q.rational.hi:ℝ) ≤ ((1/4:ℚ):ℝ) := by exact_mod_cast hq'
  push_cast at hp' hq0 hq1
  apply before_bound
  · rw [abs_of_nonpos (by linarith only [hx.2.1.2,hp'])]
    linarith only [hx.2.1.2,hp']
  · exact abs_le.mpr ⟨hq0.trans hx.2.2.1.1,hx.2.2.1.2.trans hq1⟩

theorem profiles_from_cell {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    {c : Cell} (hx : c.Contains z (Atlas.selected z 0) (Atlas.selected z 1) (r z))
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (h : terminalCheck c = true) (hk : remainingCheck c = true) :
    (0 ≤ kap z ∧ 0 ≤ lam z ∧ 0 ≤ nv z ∧ 0 ≤ et z) ∧ Bounds z := by
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [lo],by linarith only [hi]⟩
  have rr := radius21 lo hi
  have hr : r z ∈ Icc (0:ℝ) 1 := by
    unfold gamma25 at rr
    constructor <;> linarith only [rr.1,rr.2]
  exact profiles_from_endpoint lo hi hx hg (terminal_sound hx hz hr hg h) hk

theorem profiles_edge {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 119/500) :
    (0 ≤ kap z ∧ 0 ≤ lam z ∧ 0 ≤ nv z ∧ 0 ≤ et z) ∧ Bounds z := by
  have lo' : 21/100 ≤ z := by linarith only [lo]
  rcases le_or_gt z (8541/40000) with he | he
  · exact profiles_from_cell lo' hi (edge91 lo he) edgeGeo edge_checked.1 edge_checked.2
  obtain ⟨⟨c,hc,hx⟩,_⟩ := Atlas.selected_spec (by linarith only [lo]) hi
  have hn : ¬ c.Z.rational.hi ≤ 8541/40000 := by
    intro h
    have hu : (c.Z.rational.hi:ℝ) ≤ ((8541/40000:ℚ):ℝ) := by exact_mod_cast h
    push_cast at hu
    linarith only [hx.1.2,hu,he]
  have hg := List.all_eq_true.mp Atlas.checked c hc
  simp only [Cell.check,Cell.basic,Bool.and_eq_true,decide_eq_true_eq] at hg
  have ht := List.all_eq_true.mp checked_terminal c hc
  have hs := List.all_eq_true.mp checked_remaining c hc
  simp only [Bool.or_eq_true,decide_eq_true_eq,hn,false_or] at ht hs
  exact profiles_from_cell lo' hi hx hg.1.2 ht hs

end Bellman.RightPilot.Continue25
