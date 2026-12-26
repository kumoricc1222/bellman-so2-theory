import Bellman.RightPilot.Reduction
import Bellman.RightPilot.Bands0
import Bellman.RightPilot.Bands1
import Bellman.RightPilot.Bands2

open Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The numerical bands overlap at their endpoints. Only the last band is
clipped by the true weight event. No sampled-parameter inference is used. -/
theorem cover_bands {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    ∃ r : Band, ∃ gs, r.Z.Contains z ∧ r.check gs = true := by
  have u := zEvent_spec.1.2
  norm_num [zEventHi] at u
  by_cases h0 : z ≤ 6001/25000
  · refine ⟨row0, gates0, ?_, checked0⟩
    norm_num [row0, RationalInterval.Contains]
    constructor <;> linarith only [a, h0]
  by_cases h1 : z ≤ 3001/12500
  · refine ⟨row1, gates1, ?_, checked1⟩
    norm_num [row1, RationalInterval.Contains]
    constructor <;> linarith only [h0, h1]
  by_cases h2 : z ≤ 6003/25000
  · refine ⟨row2, gates2, ?_, checked2⟩
    norm_num [row2, RationalInterval.Contains]
    constructor <;> linarith only [h1, h2]
  by_cases h3 : z ≤ 1501/6250
  · refine ⟨row3, gates3, ?_, checked3⟩
    norm_num [row3, RationalInterval.Contains]
    constructor <;> linarith only [h2, h3]
  by_cases h4 : z ≤ 1201/5000
  · refine ⟨row4, gates4, ?_, checked4⟩
    norm_num [row4, RationalInterval.Contains]
    constructor <;> linarith only [h3, h4]
  by_cases h5 : z ≤ 3003/12500
  · refine ⟨row5, gates5, ?_, checked5⟩
    norm_num [row5, RationalInterval.Contains]
    constructor <;> linarith only [h4, h5]
  by_cases h6 : z ≤ 6007/25000
  · refine ⟨row6, gates6, ?_, checked6⟩
    norm_num [row6, RationalInterval.Contains]
    constructor <;> linarith only [h5, h6]
  by_cases h7 : z ≤ 751/3125
  · refine ⟨row7, gates7, ?_, checked7⟩
    norm_num [row7, RationalInterval.Contains]
    constructor <;> linarith only [h6, h7]
  by_cases h8 : z ≤ 6009/25000
  · refine ⟨row8, gates8, ?_, checked8⟩
    norm_num [row8, RationalInterval.Contains]
    constructor <;> linarith only [h7, h8]
  by_cases h9 : z ≤ 601/2500
  · refine ⟨row9, gates9, ?_, checked9⟩
    norm_num [row9, RationalInterval.Contains]
    constructor <;> linarith only [h8, h9]
  by_cases h10 : z ≤ 6011/25000
  · refine ⟨row10, gates10, ?_, checked10⟩
    norm_num [row10, RationalInterval.Contains]
    constructor <;> linarith only [h9, h10]
  by_cases h11 : z ≤ 1503/6250
  · refine ⟨row11, gates11, ?_, checked11⟩
    norm_num [row11, RationalInterval.Contains]
    constructor <;> linarith only [h10, h11]
  by_cases h12 : z ≤ 6013/25000
  · refine ⟨row12, gates12, ?_, checked12⟩
    norm_num [row12, RationalInterval.Contains]
    constructor <;> linarith only [h11, h12]
  by_cases h13 : z ≤ 24055292425199/100000000000000
  · refine ⟨row13, gates13, ?_, checked13⟩
    norm_num [row13, RationalInterval.Contains]
    constructor <;> linarith only [h12, h13]
  refine ⟨row14, gates14, ?_, checked14⟩
  norm_num [row14, RationalInterval.Contains]
  constructor <;> linarith only [h13, b, u]

/-- Exact solution on the missing S26 slab conditional only on the residual
template class. No mass, gate, or non-template hypothesis remains. -/
theorem solve_of_template {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (ht : TemplateLower z) : Solves z (zPath z) (totalLength z) := by
  obtain ⟨r, gs, h, hc⟩ := cover_bands a b
  have e := Band.reduce hc a b h ht
  have hu := b.trans zEvent_mem_slab.2
  have hp : 0 < z := by linarith
  exact of_attained hp (by linarith) (zPath_escapes (by linarith) hu)
    ((length_zPath hp (by linarith)).trans e.symm) e

end Bellman.RightPilot
