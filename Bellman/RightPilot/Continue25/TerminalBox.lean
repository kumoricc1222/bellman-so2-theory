import Bellman.RightPilot.Continue25.Terminal

open Set Bellman.SO2 Bellman.SO2.GridInterval
namespace Bellman.RightPilot.Continue25
open Arc25

def denominator (c : Cell) :=
  let g := ProfileInputs.ofCell c
  g.a.mul ((g.a.mul g.cr).add (GeoBox.hh c.Z c.R))

def factorBox (c : Cell) :=
  let g := ProfileInputs.ofCell c
  let U := g.t.sub (g.sr.mul (denominator c).inv)
  let T := (g.p.mul U).sub g.q
  (T.add T).add ((g.lengthP.mul g.sr).mul ((U.mul U).add GeoBox.one))

def terminalCheck (c : Cell) : Bool :=
  let g := ProfileInputs.ofCell c
  g.lengthSq.sqrtCheck g.lengthP &&
  decide (0 < g.lengthP.lo ∧ 0 < g.a.lo ∧ 0 < (denominator c).lo ∧ (factorBox c).hi ≤ 0)

private theorem positive_grid {I : GridInterval} {x : ℝ}
    (h : I.Contains x) (hl : 0 < I.lo) : 0 < x :=
  (div_pos (by exact_mod_cast hl) grid_positive).trans_le (contains_iff.mp h).1

theorem terminal_sound {c : Cell} {z p q r : ℝ} (h : c.Contains z p q r)
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : terminalCheck c = true) :
    ‖qProfile (pointP p q) (legB z/legA z) r (endAngle z r)‖ ≤ 1 := by
  obtain ⟨hZ,hP,hQ,hR⟩ := h
  have h1 : GeoBox.one.Contains (1:ℝ) := by
    simpa only [GeoBox.one, Rat.cast_one] using point_sound 1
  simp only [GeoBox.geometryCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hl,hh,_,_,_⟩,ha⟩,hb⟩,hhs⟩ := hg
  have hA : (GeoBox.aa c.Z).Contains (legA z) := sqrt_sound (sub_sound h1 hZ) ha
  have hB : (GeoBox.bb c.Z).Contains (legB z) := sqrt_sound hZ hb
  obtain ⟨hcr,hsr⟩ := GeoBox.trig_sound hR hl hh
  have hH : (GeoBox.hh c.Z c.R).Contains (height z r) := by
    simpa only [GeoBox.hh, height, pow_two] using
      (sqrt_sound (sub_sound h1 (mul_sound hZ (mul_sound hcr hcr))) hhs)
  simp only [terminalCheck, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hroot,hpos,ha',hd,hf⟩ := hk
  have hL := sqrt_sound (add_sound (mul_sound hP hP) (mul_sound hQ hQ)) hroot
  have hD := mul_sound hA (add_sound (mul_sound hA hcr) hH)
  have hU := sub_sound (mul_sound hB (inv_sound hA ha')) (mul_sound hsr (inv_sound hD hd))
  have hT := sub_sound (mul_sound hP hU) hQ
  have hF := add_sound (add_sound hT hT)
    (mul_sound (mul_sound hL hsr) (add_sound (mul_sound hU hU) h1))
  apply terminal_disk hz hr (positive_grid hL hpos) (positive_grid hD hd)
  have hu := (contains_iff.mp hF).2
  have hc : ((factorBox c).hi:ℝ) / (scale:ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf) grid_positive.le
  dsimp only [tangent]
  rw [two_mul]
  exact hu.trans hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_terminal : (Atlas.cells.all fun c =>
    decide (c.Z.rational.hi ≤ 8541/40000) || terminalCheck c) = true := by
  decide +kernel

end Bellman.RightPilot.Continue25
