import Bellman.RightPilot.LargeInterval
import Bellman.SO2.CisInterval
import Mathlib.Data.Real.Pi.Bounds

open Bellman.SO2
namespace Bellman.RightPilot.Large
open RationalInterval

def make (zl zh al ah bl bh sl sh : ℚ) : Fin 5 → RationalInterval :=
  ![⟨zl,zh⟩, ⟨al,ah⟩, ⟨bl,bh⟩,
    ⟨(cosInterval sh).rational.lo, (cosInterval sl).rational.hi⟩,
    ⟨(sinInterval sl).rational.lo, (sinInterval sh).rational.hi⟩]

private theorem sqrt_range {x : ℝ} {l h : ℚ} (hl : 0 ≤ l)
    (h₁ : (l : ℝ)^2 ≤ x) (h₂ : x ≤ (h : ℝ)^2) (hh : 0 ≤ h) :
    (l : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (h : ℝ) := by
  have hx : 0 ≤ x := (sq_nonneg _).trans h₁
  exact ⟨(sq_le_sq₀ (by exact_mod_cast hl) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt hx]; exact h₁),
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by exact_mod_cast hh)).mp
    (by rw [Real.sq_sqrt hx]; exact h₂)⟩

theorem make_sound {zl zh al ah bl bh sl sh : ℚ} {z σ : ℝ}
    (hz : (⟨zl,zh⟩ : RationalInterval).Contains z)
    (hs : (sl : ℝ) ≤ σ ∧ σ ≤ sh)
    (hl : 0 ≤ sl) (hh : sh ≤ 1)
    (ha : 0 ≤ al ∧ 0 ≤ ah ∧ al^2 ≤ 1-zh ∧ 1-zl ≤ ah^2)
    (hb : 0 ≤ bl ∧ 0 ≤ bh ∧ bl^2 ≤ zl ∧ zh ≤ bh^2) :
    ∀ i, (make zl zh al ah bl bh sl sh i).Contains (vars z σ i) := by
  have za : (al : ℝ) ≤ legA z ∧ legA z ≤ ah := by
    apply sqrt_range ha.1 _ _ ha.2.1
    · have : (al : ℝ)^2 ≤ 1-(zh : ℝ) := by exact_mod_cast ha.2.2.1
      exact this.trans (by linarith only [hz.2])
    · have : (1:ℝ)-(zl : ℝ) ≤ (ah : ℝ)^2 := by exact_mod_cast ha.2.2.2
      exact (by linarith only [hz.1] : 1-z ≤ 1-(zl : ℝ)).trans this
  have zb : (bl : ℝ) ≤ legB z ∧ legB z ≤ bh := by
    apply sqrt_range hb.1 _ _ hb.2.1
    · have : (bl : ℝ)^2 ≤ (zl : ℝ) := by exact_mod_cast hb.2.2.1
      exact this.trans hz.1
    · have : (zh : ℝ) ≤ (bh : ℝ)^2 := by exact_mod_cast hb.2.2.2
      exact hz.2.trans this
  have sl0 : (0 : ℝ) ≤ sl := by exact_mod_cast hl
  have sh1 : (sh : ℝ) ≤ 1 := by exact_mod_cast hh
  have slh : (sl : ℝ) ≤ sh := hs.1.trans hs.2
  have sl1 : |sl| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast (show -1 ≤ sl by linarith), by
    exact_mod_cast (show sl ≤ 1 by exact_mod_cast slh.trans sh1)⟩
  have sh1' : |sh| ≤ 1 := abs_le.mpr ⟨by linarith only [hl, (show sl ≤ sh by exact_mod_cast slh)], hh⟩
  have a := cosInterval_sound sl1
  have b := cosInterval_sound sh1'
  have c := sinInterval_sound sl1
  have d := sinInterval_sound sh1'
  have hpi : (1 : ℝ) ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
  have co₁ := Real.cos_le_cos_of_nonneg_of_le_pi (sl0.trans hs.1)
    (sh1.trans (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi)) hs.2
  have co₂ := Real.cos_le_cos_of_nonneg_of_le_pi sl0
    ((hs.2.trans sh1).trans (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi)) hs.1
  have si₁ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [sl0, Real.pi_gt_three]) ((hs.2.trans sh1).trans hpi) hs.1
  have si₂ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [sl0, hs.1, Real.pi_gt_three]) (sh1.trans hpi) hs.2
  intro i
  fin_cases i
  · exact hz
  · exact za
  · exact zb
  · exact ⟨b.1.trans co₁, co₂.trans a.2⟩
  · exact ⟨c.1.trans si₁, si₂.trans d.2⟩

end Bellman.RightPilot.Large
