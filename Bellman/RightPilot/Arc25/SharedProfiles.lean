import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Arc25.ProfileBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

theorem selected_profiles {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    let p := Atlas.selected z 0
    let q := Atlas.selected z 1
    let r := Atlas.selected z 2
    let t := legB z / legA z
    let s := endAngle z r
    (0 ≤ kappa t (u r) (u s) ∧ 0 ≤ t ∧
      0 ≤ weight (legA z) (legB z) t (direction (pointP p q)) (u r) (u s) ∧
      0 ≤ nu (legB z) (direction (pointP p q)) ∧ 0 ≤ eta (direction (pointP p q))) ∧
    (∀ δ ∈ Icc s r, ‖qProfile (pointP p q) t r δ‖ ≤ 1 ∧ ‖xProfile t r s δ‖ ≤ 1) := by
  obtain ⟨c, hc, hz⟩ := shared_profile_cover lo hi
  have hm : c ∈ Atlas.cells := by
    rcases hc with h | h | h <;> subst c <;> simp [Atlas.cells]
  have hk : (ProfileInputs.ofCell c).check = true := by
    rcases hc with h | h | h <;> subst c
    · exact ProfileInputs.checked138
    · exact ProfileInputs.checked139
    · exact ProfileInputs.checked140
  obtain ⟨hx,_⟩ := Atlas.selected_mem hm hz
  have hv := List.all_eq_true.mp Atlas.checked c hm
  simp only [Cell.check, Cell.basic, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hzr : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith, by linarith⟩
  have hrr : Atlas.selected z 2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨⟨⟨_,_,hl,hh⟩,_⟩,_⟩ := hv
    have l : (0:ℝ) ≤ c.R.rational.lo := by exact_mod_cast hl
    have u : (c.R.rational.hi:ℝ) ≤ 1 := by exact_mod_cast hh
    exact ⟨l.trans hx.2.2.2.1, hx.2.2.2.2.trans u⟩
  exact cell_profiles hx hzr hrr hv.1.2 hk

/-- The common junction of the two profiles. -/
def gamma25 : ℝ := 7/100

end
end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25
open Bellman.SO2.GridInterval

def windowCheck (c : Cell) : Bool := decide
  (0 < (GeoBox.cc c.Z c.R).lo ∧
   100 * (GeoBox.ss c.Z c.R).hi < 7 * (GeoBox.cc c.Z c.R).lo ∧
   7 * GridInterval.scale < 100 * c.R.lo)

set_option maxHeartbeats 0 in
theorem window138 : windowCheck Atlas.cell138 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem window139 : windowCheck Atlas.cell139 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem window140 : windowCheck Atlas.cell140 = true := by decide +kernel

theorem window_sound {c : Cell} {z p q r : ℝ} (h : c.Contains z p q r)
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hw : windowCheck c = true) :
    0 ≤ endAngle z r ∧ endAngle z r < gamma25 ∧ gamma25 < r := by
  obtain ⟨hZ,_,_,hR⟩ := h
  simp only [GeoBox.geometryCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hl,hh,ha0,hbg,hden⟩,ha⟩,hb⟩,hhs⟩ := hg
  have h1 : GeoBox.one.Contains (1:ℝ) := by
    simpa only [GeoBox.one, Rat.cast_one] using point_sound 1
  have hA : (GeoBox.aa c.Z).Contains (legA z) := sqrt_sound (sub_sound h1 hZ) ha
  have hB : (GeoBox.bb c.Z).Contains (legB z) := sqrt_sound hZ hb
  obtain ⟨hcr,hsr⟩ := GeoBox.trig_sound hR hl hh
  have hH : (GeoBox.hh c.Z c.R).Contains (height z r) := by
    simpa only [GeoBox.hh, height, pow_two] using
      (sqrt_sound (sub_sound h1 (mul_sound hZ (mul_sound hcr hcr))) hhs)
  have hc : (GeoBox.cc c.Z c.R).Contains (cosEnd z r) :=
    add_sound (mul_sound hA hH) (mul_sound hZ hcr)
  have hs : (GeoBox.ss c.Z c.R).Contains (sinEnd z r) :=
    sub_sound (mul_sound hB hH) (mul_sound (mul_sound hA hB) hcr)
  simp only [windowCheck, decide_eq_true_eq] at hw
  have hp : (0:ℝ) < cosEnd z r := by
    have hp' : (0:ℝ) < ((GeoBox.cc c.Z c.R).lo : ℝ) := by exact_mod_cast hw.1
    exact (div_pos hp' grid_positive).trans_le (contains_iff.mp hc).1
  have hq : sinEnd z r / cosEnd z r < (7/100:ℝ) := by
    apply (div_lt_iff₀ hp).2
    have a := (contains_iff.mp hs).2
    have b := (contains_iff.mp hc).1
    have d : (100:ℝ)*((GeoBox.ss c.Z c.R).hi:ℝ) <
        7*((GeoBox.cc c.Z c.R).lo:ℝ) := by exact_mod_cast hw.2.1
    have d' := (div_lt_div_iff_of_pos_right grid_positive).2 d
    simp only [mul_div_assoc] at d'
    linarith only [a,b,d']
  have hqr : endAngle z r < (7/100:ℝ) := by
    unfold endAngle
    calc
      Real.arctan (sinEnd z r / cosEnd z r) < Real.arctan (7/100) :=
        Real.arctan_lt_arctan hq
      _ ≤ Real.arctan (Real.tan (7/100)) := Real.arctan_le_arctan
        (Real.le_tan (by norm_num) (by linarith [Real.pi_gt_three]))
      _ = _ := Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hr' : (7/100:ℝ) < r := by
    have a := (contains_iff.mp hR).1
    have b : (7:ℝ)*scale < 100*(c.R.lo:ℝ) := by exact_mod_cast hw.2.2
    have b' : (7/100:ℝ) < (c.R.lo:ℝ)/scale := by
      apply (lt_div_iff₀ grid_positive).2
      linarith only [b]
    exact b'.trans_le a
  exact ⟨(endAngle_spec hz hr).2.2.1, hqr, hr'⟩

theorem selected_window {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    0 ≤ endAngle z (Atlas.selected z 2) ∧
      endAngle z (Atlas.selected z 2) < gamma25 ∧ gamma25 < Atlas.selected z 2 := by
  obtain ⟨c,hc,hz⟩ := shared_profile_cover lo hi
  have hm : c ∈ Atlas.cells := by
    rcases hc with h | h | h <;> subst c <;> simp [Atlas.cells]
  have hw : windowCheck c = true := by
    rcases hc with h | h | h <;> subst c
    · exact window138
    · exact window139
    · exact window140
  obtain ⟨hx,_⟩ := Atlas.selected_mem hm hz
  have hv := List.all_eq_true.mp Atlas.checked c hm
  simp only [Cell.check, Cell.basic, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hzr : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith, by linarith⟩
  have hrr : Atlas.selected z 2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨⟨⟨_,_,hl,hh⟩,_⟩,_⟩ := hv
    have l : (0:ℝ) ≤ c.R.rational.lo := by exact_mod_cast hl
    have u : (c.R.rational.hi:ℝ) ≤ 1 := by exact_mod_cast hh
    exact ⟨l.trans hx.2.2.2.1, hx.2.2.2.2.trans u⟩
  exact window_sound hx hzr hrr hv.1.2 hw

end Bellman.RightPilot.Arc25
