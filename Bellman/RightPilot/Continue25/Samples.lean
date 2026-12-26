import Bellman.RightPilot.Continue25.Caps
import Bellman.RightPilot.Continue25.Price

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem samples_ok : SampleBounds := by
  intro p hp
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price0
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price1
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price2
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price3
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price4
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price5
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price6
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price7
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price8
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price9
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price10
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price11
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price12
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price13
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price14
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price15
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price16
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price17
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price18
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price19
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price20
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price21
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price22
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price23
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price24
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price25
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price26
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price27
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price28
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price29
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price30
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price31
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price32
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price33
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price34
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price35
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price36
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price37
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price38
  · simpa only [arcMass,Rat.cast_div,Rat.cast_ofNat] using Price.price39

end Bellman.RightPilot.Continue25
