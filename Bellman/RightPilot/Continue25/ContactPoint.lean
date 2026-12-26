import Bellman.RightPilot.Continue25.PriceBase

open Set Bellman.SO2 Bellman.RightPilot.Arc25
open Bellman.RightPilot.Arc25.Atlas Bellman.RightPilot.Continue25.Price
namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A point enclosure for the selected root at the contact parameter. -/
def contactCell : Cell :=
  ⟨⟨21300000000000,21300000000000⟩,
   ⟨-72676714580897-1000000,-72676714580897+1000000⟩,
   ⟨-23200622615743-1000000,-23200622615743+1000000⟩,
   ⟨16091934578472-1000000,16091934578472+1000000⟩⟩

theorem contact_geo : GeoBox.geometryCheck contactCell.Z contactCell.P contactCell.Q contactCell.R = true := by
  decide +kernel

theorem contact_mem :
    contactCell.Contains (213/1000) (selected (213/1000) 0)
      (selected (213/1000) 1) (selected (213/1000) 2) := by
  have hz : contactCell.Z.Contains (213/1000) := by
    rw [GridInterval.contains_iff]
    norm_num [contactCell,GridInterval.scale]
  have hu : contactCell.UniqueRoot := Cell.rootCheck_sound (Q := pre90) (by decide +kernel)
  obtain ⟨x,⟨hx,he⟩,_⟩ := hu _ hz
  have hh : nested contactCell.Z cell90.Z ∧ nested contactCell.P cell90.P ∧
      nested contactCell.Q cell90.Q ∧ nested contactCell.R cell90.R := by decide +kernel
  have hb : cell90.Contains (213/1000) (x 0) (x 1) (x 2) :=
    ⟨nested_mem hh.1 hx.1,nested_mem hh.2.1 hx.2.1,
      nested_mem hh.2.2.1 hx.2.2.1,nested_mem hh.2.2.2 hx.2.2.2⟩
  have hp : cell90 ∈ cells := List.mem_iff_getElem.mpr ⟨90,by decide,rfl⟩
  have e : selected (213/1000) = x := selected_eq ⟨⟨cell90,hp,hb⟩,he⟩
  rwa [e]

theorem contact_price :
    mass (213/1000) (Gap.P (213/1000)) (Gap.r (213/1000)) (Gap.s (213/1000)) <
      424807/200000 := by
  have hp : cell90 ∈ cells := List.mem_iff_getElem.mpr ⟨90,by decide,rfl⟩
  have hu : contactCell.UniqueRoot := Cell.rootCheck_sound (Q := pre90) (by decide +kernel)
  have h := point_bound (z := (213/1000:ℝ)) hp (c := contactCell)
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [contactCell,GridInterval.scale])
    (by norm_num) (409427649286/1000000000000) (424807/200000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

end Bellman.RightPilot.Continue25
