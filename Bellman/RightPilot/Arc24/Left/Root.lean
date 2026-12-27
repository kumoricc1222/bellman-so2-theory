import Bellman.RightPilot.Arc24.Branch

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Left
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Signed root cell for the continuation to the left of 21/100. -/
def cell : Cell :=
  ⟨⟨20700000000000,21000000000000⟩, ⟨28975829600000,30274287400000⟩,
    ⟨16461423600000,17127829600000⟩, ⟨0,0⟩⟩

def preconditioner : Cell.Preconditioner :=
  !![297313803/125000000, -7249613/12500000, 0;
     381448743/1000000000, 548615799/1000000000, 0;
     0, 0, 1]

theorem checked : Box.check Equations.residual cell preconditioner = some true := by
  decide +kernel

def interval := Icc (207/1000:ℝ) (21/100)

theorem parameter {z : ℝ} : cell.Z.Contains z ↔ z ∈ interval := by
  rw [GridInterval.contains_iff]
  norm_num [cell, GridInterval.scale, interval, Set.mem_Icc]

theorem unique {z : ℝ} (hz : z ∈ interval) :
    ∃! x : Vec, x ∈ cell.domain ∧ Equations.system z x = 0 :=
  Box.unique checked (parameter.mpr hz)

noncomputable def selected (z : ℝ) : Vec := by
  classical
  exact
  if hz : z ∈ interval then (unique hz).exists.choose else 0

theorem spec {z : ℝ} (hz : z ∈ interval) :
    selected z ∈ cell.domain ∧ Equations.system z (selected z) = 0 := by
  rw [selected, dif_pos hz]
  exact (unique hz).exists.choose_spec

theorem continuous : ContinuousOn selected interval := by
  have h : {z : ℝ | cell.Z.Contains z} = interval := Set.ext fun _ => parameter
  rw [← h]
  exact Box.continuous_branch checked selected fun _ hz => spec (parameter.mp hz)

theorem forces {z : ℝ} (hz : z ∈ interval) :
    Equations.force z (selected z 0) (selected z 1) 0 = 0 ∧
    Equations.force z (selected z 0) (selected z 1) 1 = 0 ∧ selected z 2 = 0 :=
  ⟨congrFun (spec hz).2 0, congrFun (spec hz).2 1, congrFun (spec hz).2 2⟩

/-- A separately checked point box contained in both adjacent cells. -/
def joint : Cell :=
  ⟨⟨21000000000000,21000000000000⟩, ⟨30045234100000,30045434100000⟩,
    ⟨16563552100000,16563752100000⟩, ⟨0,0⟩⟩

def jointQ : Cell.Preconditioner :=
  !![1216680119/500000000, -293048031/500000000, 0;
     90526393/250000000, 554134191/1000000000, 0;
     0, 0, 1]

theorem joint_checked : Box.check Equations.residual joint jointQ = some true := by
  decide +kernel

private theorem domain_mono {a b : Cell} {z : ℝ}
    (ha : a.Z.Contains z) (hb : b.Z.Contains z)
    (h : b.P.lo ≤ a.P.lo ∧ a.P.hi ≤ b.P.hi ∧ b.Q.lo ≤ a.Q.lo ∧ a.Q.hi ≤ b.Q.hi ∧
      b.R.lo ≤ a.R.lo ∧ a.R.hi ≤ b.R.hi) {x : Vec} (hx : x ∈ a.domain) :
    x ∈ b.domain := by
  have sub {A B : GridInterval} (hl : B.lo ≤ A.lo) (hr : A.hi ≤ B.hi)
      {t : ℝ} (hm : A.Contains t) : B.Contains t := by
    rw [GridInterval.contains_iff] at hm ⊢
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hl) GridInterval.grid_positive.le).trans hm.1,
      hm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hr) GridInterval.grid_positive.le)⟩
  have hm := (Cell.domain_coords ha).mp hx
  exact (Cell.domain_coords hb).mpr
    ⟨hb, sub h.1 h.2.1 hm.2.1, sub h.2.2.1 h.2.2.2.1 hm.2.2.1,
      sub h.2.2.2.2.1 h.2.2.2.2.2 hm.2.2.2⟩

theorem joint_parameter : joint.Z.Contains (21/100:ℝ) := by
  rw [GridInterval.contains_iff]
  norm_num [joint, GridInterval.scale]

theorem at_junction : selected (21/100) = Band.selected (21/100) := by
  have hz : (21/100:ℝ) ∈ interval := ⟨by norm_num,le_rfl⟩
  have hz' : (21/100:ℝ) ∈ Band.interval := ⟨le_rfl,by norm_num⟩
  obtain ⟨x,⟨hx,he⟩,_⟩ := Box.unique joint_checked joint_parameter
  have h₁ : x ∈ cell.domain := domain_mono joint_parameter (parameter.mpr hz)
    (by decide) hx
  have h₂ : x ∈ Band.cell.domain := domain_mono joint_parameter (Band.parameter.mpr hz')
    (by decide) hx
  exact ((unique hz).unique (spec hz) ⟨h₁,he⟩).trans
    ((Band.unique hz').unique ⟨h₂,he⟩ (Band.spec hz'))

end Bellman.RightPilot.Arc24.Left
