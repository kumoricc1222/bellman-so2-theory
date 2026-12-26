import Bellman.RightPilot.Arc25.MassPoints

open Set Bellman.SO2 Bellman.RightPilot.Arc25
open Bellman.RightPilot.Arc25.Atlas
namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A sub-box of cell 91, centred near the middle of the truncated interval. -/
def edgeCell : Cell :=
  ⟨⟨21337500000000,21352500000000⟩,
   ⟨-72663398254013-15918634346,-72663398254013+15918634346⟩,
   ⟨-23191815933452-13916540716,-23191815933452+13916540716⟩,
   ⟨16003167922174-49449835093,16003167922174+49449835093⟩⟩

theorem edgeGeo : GeoBox.geometryCheck edgeCell.Z edgeCell.P edgeCell.Q edgeCell.R = true := by
  decide +kernel

theorem edge91 {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 8541/40000) :
    edgeCell.Contains z (selected z 0) (selected z 1) (selected z 2) := by
  have hz : edgeCell.Z.Contains z := by
    rw [GridInterval.contains_iff]
    norm_num [edgeCell,GridInterval.scale]
    constructor <;> linarith
  have hu : edgeCell.UniqueRoot := Cell.rootCheck_sound (Q := pre91) (by decide +kernel)
  obtain ⟨x,⟨hx,he⟩,_⟩ := hu z hz
  have hh : nested edgeCell.Z cell91.Z ∧ nested edgeCell.P cell91.P ∧
      nested edgeCell.Q cell91.Q ∧ nested edgeCell.R cell91.R := by decide +kernel
  have hb : cell91.Contains z (x 0) (x 1) (x 2) :=
    ⟨nested_mem hh.1 hx.1,nested_mem hh.2.1 hx.2.1,
      nested_mem hh.2.2.1 hx.2.2.1,nested_mem hh.2.2.2 hx.2.2.2⟩
  have hp : cell91 ∈ cells := List.mem_iff_getElem.mpr ⟨91,by decide,rfl⟩
  have e : selected z = x := selected_eq ⟨⟨cell91,hp,hb⟩,he⟩
  rwa [e]

end Bellman.RightPilot.Continue25
