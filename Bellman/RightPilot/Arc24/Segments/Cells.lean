import Bellman.RightPilot.Arc24.Localized

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Segments
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

def c0 : Cell := ⟨⟨21000000000000,21042187500000⟩, ⟨30035785800000,30173626400000⟩, ⟨16492901300000,16568887500000⟩, ⟨0,0⟩⟩
private def q0 : Cell.Preconditioner :=
  !![2441223749/1000000000, -586961139/1000000000, 0;
     35935959/100000000, 55491289/100000000, 0;
     0, 0, 1]

def c1 : Cell := ⟨⟨21042187500000,21084375000000⟩, ⟨30154574500000,30292726700000⟩, ⟨16427025300000,16503323900000⟩, ⟨0,0⟩⟩
private def q1 : Cell.Preconditioner :=
  !![2457064779/1000000000, -117738773/200000000, 0;
     353848043/1000000000, 69559033/125000000, 0;
     0, 0, 1]

def c2 : Cell := ⟨⟨21084375000000,21126562500000⟩, ⟨30273630000000,30412094200000⟩, ⟨16360877100000,16437487700000⟩, ⟨0,0⟩⟩
private def q2 : Cell.Preconditioner :=
  !![1236529889/500000000, -118086001/200000000, 0;
     348310093/1000000000, 279017133/500000000, 0;
     0, 0, 1]

def c3 : Cell := ⟨⟨21126562500000,21168750000000⟩, ⟨30392952700000,30531728700000⟩, ⟨16294457000000,16371379200000⟩, ⟨0,0⟩⟩
private def q3 : Cell.Preconditioner :=
  !![1244605567/500000000, -296084781/500000000, 0;
     171372681/500000000, 139899723/250000000, 0;
     0, 0, 1]

def c4 : Cell := ⟨⟨21168750000000,21210937500000⟩, ⟨30512542300000,30651630100000⟩, ⟨16227765300000,16304998900000⟩, ⟨0,0⟩⟩
private def q4 : Cell.Preconditioner :=
  !![2505521263/1000000000, -593912533/1000000000, 0;
     337153473/1000000000, 280583069/500000000, 0;
     0, 0, 1]

def c5 : Cell := ⟨⟨21210937500000,21253125000000⟩, ⟨30632398900000,30771798500000⟩, ⟨16160802500000,16238346900000⟩, ⟨0,0⟩⟩
private def q5 : Cell.Preconditioner :=
  !![2521992657/1000000000, -14891473/25000000, 0;
     33153403/100000000, 281367999/500000000, 0;
     0, 0, 1]

def c6 : Cell := ⟨⟨21253125000000,21295312500000⟩, ⟨30752522300000,30892233700000⟩, ⟨16093568700000,16171423700000⟩, ⟨0,0⟩⟩
private def q6 : Cell.Preconditioner :=
  !![1269313929/500000000, -119481743/200000000, 0;
     81471661/250000000, 564308467/1000000000, 0;
     0, 0, 1]

def c7 : Cell := ⟨⟨21295312500000,21337500000000⟩, ⟨30872912700000,31012935900000⟩, ⟨16026064300000,16104229500000⟩, ⟨0,0⟩⟩
private def q7 : Cell.Preconditioner :=
  !![2555429473/1000000000, -299580963/500000000, 0;
     160105449/500000000, 282941771/500000000, 0;
     0, 0, 1]

def cells : List Cell := [c0,c1,c2,c3,c4,c5,c6,c7]

private theorem checked0 : Box.check Equations.residual c0 q0 = some true := by
  decide +kernel
private theorem nested0 : Band.nested c0 = true := by decide

private theorem checked1 : Box.check Equations.residual c1 q1 = some true := by
  decide +kernel
private theorem nested1 : Band.nested c1 = true := by decide

private theorem checked2 : Box.check Equations.residual c2 q2 = some true := by
  decide +kernel
private theorem nested2 : Band.nested c2 = true := by decide

private theorem checked3 : Box.check Equations.residual c3 q3 = some true := by
  decide +kernel
private theorem nested3 : Band.nested c3 = true := by decide

private theorem checked4 : Box.check Equations.residual c4 q4 = some true := by
  decide +kernel
private theorem nested4 : Band.nested c4 = true := by decide

private theorem checked5 : Box.check Equations.residual c5 q5 = some true := by
  decide +kernel
private theorem nested5 : Band.nested c5 = true := by decide

private theorem checked6 : Box.check Equations.residual c6 q6 = some true := by
  decide +kernel
private theorem nested6 : Band.nested c6 = true := by decide

private theorem checked7 : Box.check Equations.residual c7 q7 = some true := by
  decide +kernel
private theorem nested7 : Band.nested c7 = true := by decide


private theorem assemble {z : ℝ} (hz : z ∈ Band.interval) {c : Cell}
    (hc : c ∈ cells) {Q : Cell.Preconditioner}
    (hcheck : Box.check Equations.residual c Q = some true)
    (hn : Band.nested c = true) (ht : c.Z.Contains z) :
    ∃ c ∈ cells, c.Z.Contains z ∧ Band.selected z ∈ c.domain :=
  ⟨c, hc, ht, Band.localized hcheck hn hz ht⟩

theorem cover {z : ℝ} (hz : z ∈ Band.interval) :
    ∃ c ∈ cells, c.Z.Contains z ∧ Band.selected z ∈ c.domain := by
  by_cases h0 : z ≤ (13467/64000:ℝ)
  · apply assemble hz (c := c0) (by simp [cells]) checked0 nested0
    rw [GridInterval.contains_iff]
    norm_num [c0, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0]
  by_cases h1 : z ≤ (6747/32000:ℝ)
  · apply assemble hz (c := c1) (by simp [cells]) checked1 nested1
    rw [GridInterval.contains_iff]
    norm_num [c1, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1]
  by_cases h2 : z ≤ (13521/64000:ℝ)
  · apply assemble hz (c := c2) (by simp [cells]) checked2 nested2
    rw [GridInterval.contains_iff]
    norm_num [c2, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2]
  by_cases h3 : z ≤ (3387/16000:ℝ)
  · apply assemble hz (c := c3) (by simp [cells]) checked3 nested3
    rw [GridInterval.contains_iff]
    norm_num [c3, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2, h3]
  by_cases h4 : z ≤ (543/2560:ℝ)
  · apply assemble hz (c := c4) (by simp [cells]) checked4 nested4
    rw [GridInterval.contains_iff]
    norm_num [c4, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2, h3, h4]
  by_cases h5 : z ≤ (6801/32000:ℝ)
  · apply assemble hz (c := c5) (by simp [cells]) checked5 nested5
    rw [GridInterval.contains_iff]
    norm_num [c5, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2, h3, h4, h5]
  by_cases h6 : z ≤ (13629/64000:ℝ)
  · apply assemble hz (c := c6) (by simp [cells]) checked6 nested6
    rw [GridInterval.contains_iff]
    norm_num [c6, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2, h3, h4, h5, h6]
  · apply assemble hz (c := c7) (by simp [cells]) checked7 nested7
    rw [GridInterval.contains_iff]
    norm_num [c7, GridInterval.scale]
    constructor <;> linarith only [hz.1, hz.2, h0, h1, h2, h3, h4, h5, h6]

end Bellman.RightPilot.Arc24.Segments
