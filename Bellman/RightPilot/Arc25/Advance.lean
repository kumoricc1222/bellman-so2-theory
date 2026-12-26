import Bellman.RightPilot.Arc25.Speed
import Bellman.RightPilot.Arc25.Joined

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Comparison

noncomputable def corrected (z p q r : ℝ) :=
  total z p q r + legB z*(endAngle z r - Real.sin (endAngle z r))

theorem corrected_eq {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    (estimate false).eval ![z,p,q,r] = corrected z p q r := by
  rw [estimate_eval false hz hr]
  have ha := (legA_pos (by linarith only [hz.2] : z < 1)).ne'
  simp only [Bool.false_eq_true, if_false,approx,corrected,total,mass,S28.radius]
  field_simp
  ring

theorem speed_result {c : Cell} {z w : ℝ} {x y : Vec}
    (ha : c.admissible) (hc : speedCheck c = some true) (h : z < w)
    (hx : c.Contains z (x 0) (x 1) (x 2)) (hy : c.Contains w (y 0) (y 1) (y 2))
    (h₀ : |y 0-x 0| ≤ w-z) (h₁ : |y 1-x 1| ≤ 2*(w-z))
    (h₂ : |y 2-x 2| ≤ 17/5*(w-z)) :
    43/100*(w-z) ≤ corrected w (y 0) (y 1) (y 2) - corrected z (x 0) (x 1) (x 2) ∧
    |Real.sin (endAngle w (y 2)) - Real.sin (endAngle z (x 2))| ≤ w-z := by
  simp only [speedCheck,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    decide_eq_true_eq] at hc
  obtain ⟨L,hL,S,hS,a,b,d⟩ := hc
  have hl := speed_sound h hx hy h₀ h₁ h₂ hL
  have hsin := speed_sound h hx hy h₀ h₁ h₂ hS
  obtain ⟨hz,rx⟩ := ha.range (x := x) hx.1 ((Cell.domain_coords hx.1).mpr hx)
  obtain ⟨hw,ry⟩ := ha.range (x := y) hy.1 ((Cell.domain_coords hy.1).mpr hy)
  rw [corrected_eq hw ry,corrected_eq hz rx] at hl
  rw [sine_eval,sine_eval,← (endAngle_spec hw ry).2.1,← (endAngle_spec hz rx).2.1] at hsin
  have al := (Rat.cast_le (K := ℝ)).mpr a
  have bl := (Rat.cast_le (K := ℝ)).mpr b
  have dl := (Rat.cast_le (K := ℝ)).mpr d
  push_cast at al bl dl
  have hp := sub_pos.mpr h
  refine ⟨(le_div_iff₀ hp).mp (al.trans hl.1),?_⟩
  have he := abs_le.mpr (And.intro (bl.trans hsin.1) (hsin.2.trans dl))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul] at he
  exact he

end Bellman.RightPilot.Arc25.Comparison
