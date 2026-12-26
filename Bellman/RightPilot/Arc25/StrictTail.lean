import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Arc25.Positive

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25

private def strictCheck (c : Cell) : Bool :=
  decide (c.Z.rational.hi < 87/500 ∨ 0 < (GeoBox.thirdBox c.Z c.P c.Q c.R).lo)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem strict_checked : Atlas.cells.all strictCheck = true := by
  decide +kernel

private theorem third_strict {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hc : c.check = true)
    (hp : strictCheck c = true) (hzlo : 87/500 ≤ z) : 0 < third z p q r := by
  obtain ⟨hZ,hP,hQ,hR⟩ := h
  simp only [Cell.check, Cell.basic, Geo.valid, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨a,b,d,e⟩,hg⟩,_,_⟩ := hc
  have ha := (Rat.cast_lt (K := ℝ)).mpr a
  have hb := (Rat.cast_lt (K := ℝ)).mpr b
  have hd := (Rat.cast_le (K := ℝ)).mpr d
  have he := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at ha hb hd he
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨ha.trans_le hZ.1,hZ.2.trans_lt hb⟩
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hd.trans hR.1,hR.2.trans he⟩
  have hf := GeoBox.geometry_sound hZ hP hQ hR hz hr hg
  have ht : (GeoBox.thirdBox c.Z c.P c.Q c.R).Contains (third z p q r) :=
    hf.2.2.2.2.2.2.2.2.1
  rcases (of_decide_eq_true hp : c.Z.rational.hi < 87/500 ∨
      0 < (GeoBox.thirdBox c.Z c.P c.Q c.R).lo) with hlt | hpos
  · have hl : (c.Z.rational.hi : ℝ) < 87/500 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hlt
    exact False.elim ((not_lt_of_ge hzlo) (hZ.2.trans_lt hl))
  · exact (div_pos (by exact_mod_cast hpos) GridInterval.grid_positive).trans_le
      (GridInterval.contains_iff.mp ht).1

namespace Atlas

theorem third_tail_pos {z : ℝ} (lo : 87/500 ≤ z) (hi : z ≤ 119/500) :
    0 < third z (selected z 0) (selected z 1) (selected z 2) := by
  obtain ⟨c,hc,hz⟩ := covers (by linarith only [lo]) hi
  exact third_strict (selected_mem hc hz).1 (List.all_eq_true.mp checked c hc)
    (List.all_eq_true.mp strict_checked c hc) lo

end Atlas
end Bellman.RightPilot.Arc25
