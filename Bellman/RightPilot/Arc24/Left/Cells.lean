import Bellman.RightPilot.Arc24.Left.Root

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Left
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

def c0 : Cell := ⟨⟨20700000000000,20775000000000⟩,
  ⟨29190590600000,29433545800000⟩,⟨16899521000000,17031651800000⟩,⟨0,0⟩⟩
private def q0 : Cell.Preconditioner :=
  !![2338562109/1000000000, -71925271/125000000, 0;
     395750969/1000000000, 544498979/1000000000, 0; 0,0,1]

def c1 : Cell := ⟨⟨20775000000000,20850000000000⟩,
  ⟨29398541700000,29642492900000⟩,⟨16785268700000,16918391100000⟩,⟨0,0⟩⟩
private def q1 : Cell.Preconditioner :=
  !![2365083547/1000000000, -289222023/500000000, 0;
     77247059/200000000, 136810357/250000000, 0; 0,0,1]

def c2 : Cell := ⟨⟨20850000000000,20925000000000⟩,
  ⟨29607336900000,29852284700000⟩,⟨16670151100000,16804262900000⟩,⟨0,0⟩⟩
private def q2 : Cell.Preconditioner :=
  !![2392050011/1000000000, -29074837/50000000, 0;
     376642733/1000000000, 68749033/125000000, 0; 0,0,1]

def c3 : Cell := ⟨⟨20925000000000,21000000000000⟩,
  ⟨29816976300000,30062920900000⟩,⟨16554169800000,16689269400000⟩,⟨0,0⟩⟩
private def q3 : Cell.Preconditioner :=
  !![604868341/250000000, -584560253/1000000000, 0;
     36697139/100000000, 276375731/500000000, 0; 0,0,1]

def cells : List Cell := [c0,c1,c2,c3]

private theorem checked0 : Box.check Equations.residual c0 q0 = some true := by
  decide +kernel
private theorem checked1 : Box.check Equations.residual c1 q1 = some true := by
  decide +kernel
private theorem checked2 : Box.check Equations.residual c2 q2 = some true := by
  decide +kernel
private theorem checked3 : Box.check Equations.residual c3 q3 = some true := by
  decide +kernel

private def nested (c : Cell) : Bool := decide
  (cell.P.lo ≤ c.P.lo ∧ c.P.hi ≤ cell.P.hi ∧ cell.Q.lo ≤ c.Q.lo ∧ c.Q.hi ≤ cell.Q.hi ∧
   cell.R.lo ≤ c.R.lo ∧ c.R.hi ≤ cell.R.hi)

open private domain_mono from Bellman.RightPilot.Arc24.Left.Root in
private theorem localized {c : Cell} {Q : Cell.Preconditioner}
    (hc : Box.check Equations.residual c Q = some true) (hn : nested c = true)
    {z : ℝ} (hz : z ∈ interval) (ht : c.Z.Contains z) : selected z ∈ c.domain := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := Box.unique hc ht
  have hn' := of_decide_eq_true hn
  have hp := domain_mono ht (parameter.mpr hz) hn' hx
  rw [(unique hz).unique (spec hz) ⟨hp,he⟩]
  exact hx

private theorem assemble {z : ℝ} (hz : z ∈ interval) {c : Cell}
    (hc : c ∈ cells) {Q : Cell.Preconditioner}
    (hcheck : Box.check Equations.residual c Q = some true)
    (hn : nested c = true) (ht : c.Z.Contains z) :
    ∃ c ∈ cells, c.Z.Contains z ∧ selected z ∈ c.domain :=
  ⟨c,hc,ht,localized hcheck hn hz ht⟩

theorem cover {z : ℝ} (hz : z ∈ interval) :
    ∃ c ∈ cells, c.Z.Contains z ∧ selected z ∈ c.domain := by
  by_cases h0 : z ≤ (831/4000:ℝ)
  · apply assemble hz (c := c0) (by simp [cells]) checked0 (by decide)
    rw [GridInterval.contains_iff]
    norm_num [c0, GridInterval.scale]
    constructor <;> linarith only [hz.1,h0]
  by_cases h1 : z ≤ (417/2000:ℝ)
  · apply assemble hz (c := c1) (by simp [cells]) checked1 (by decide)
    rw [GridInterval.contains_iff]
    norm_num [c1, GridInterval.scale]
    constructor <;> linarith only [h0,h1]
  by_cases h2 : z ≤ (837/4000:ℝ)
  · apply assemble hz (c := c2) (by simp [cells]) checked2 (by decide)
    rw [GridInterval.contains_iff]
    norm_num [c2, GridInterval.scale]
    constructor <;> linarith only [h1,h2]
  · apply assemble hz (c := c3) (by simp [cells]) checked3 (by decide)
    rw [GridInterval.contains_iff]
    norm_num [c3, GridInterval.scale]
    constructor <;> linarith only [hz.2,h2]

end Bellman.RightPilot.Arc24.Left
