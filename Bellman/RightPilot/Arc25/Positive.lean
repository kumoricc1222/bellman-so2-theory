import Bellman.RightPilot.Arc25.Atlas

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25

def Cell.thirdPositiveCheck (c : Cell) : Bool :=
  decide (c.Z.rational.hi < 87/500 ∨ 0 ≤ (GeoBox.thirdBox c.Z c.P c.Q c.R).lo)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_positive_checked : Atlas.cells.all Cell.thirdPositiveCheck = true := by
  decide +kernel

private theorem Cell.third_positive {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hc : c.check = true)
    (hp : c.thirdPositiveCheck = true) (hzlo : 87/500 ≤ z) : 0 ≤ third z p q r := by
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
      0 ≤ (GeoBox.thirdBox c.Z c.P c.Q c.R).lo) with hlt | hpos
  · have hl : (c.Z.rational.hi : ℝ) < 87/500 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hlt
    exact False.elim ((not_lt_of_ge hzlo) (hZ.2.trans_lt hl))
  · exact (div_nonneg (by exact_mod_cast hpos) GridInterval.grid_positive.le).trans
      (GridInterval.contains_iff.mp ht).1

theorem third_positive {c : Cell} (hc : c ∈ Atlas.cells) {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : 87/500 ≤ z) : 0 ≤ third z p q r :=
  Cell.third_positive h (List.all_eq_true.mp Atlas.checked c hc)
    (List.all_eq_true.mp third_positive_checked c hc) hz

end Bellman.RightPilot.Arc25
