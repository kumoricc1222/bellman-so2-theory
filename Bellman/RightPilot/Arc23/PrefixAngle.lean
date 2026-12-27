import Bellman.RightPilot.Arc23.Reflection
import Bellman.RightPilot.Arc24.Candidate
import Bellman.RightPilot.Arc24.OtherDisk
import Bellman.RightPilot.Arc24.Jumps
import Mathlib.Tactic.LinearCombination

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc23.PrefixAngle
noncomputable section

/-- The endpoint relation in the S24 chart, in the signs used by S23. -/
theorem endpoint_relation {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    legA z * Real.sin (endAngle z r) =
      legB z * (Real.cos (endAngle z r) - Real.cos r) := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  rw [hc, hs]
  unfold sinEnd cosEnd
  have hab := legs_sq hz.1.le (show z ≤ 1 by linarith only [hz.2])
  have hb := legB_sq hz.1.le
  linear_combination -(legB z * Real.cos r) * hab + (legB z * Real.cos r) * hb

/-- Eliminate the S24 weight using the endpoint equation. -/
private theorem eliminate {a b L ν η c d x y : ℝ} (ha : a ≠ 0)
    (hab : a^2+b^2=1) (he : a*d = b*(c-x))
    (hl : L = c + (b/a)*(y+d) + η - a*ν) :
    c = a^2*L - a*b*y + b^2*x - a^2*η + a^3*ν := by
  have hl' : a*L = a*c + b*(y+d) + a*η - a^2*ν := by
    rw [hl]
    field_simp [ha] <;> ring
  linear_combination -a*hl' - b*he - c*hab

/-- A nonnegative cosine identifies the square root with the S24 first
component. This is the only sign choice needed in the elimination. -/
private theorem eta_eq {z χ : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hc : 0 ≤ Real.cos χ) :
    Reflection.eta (legB z) (Arc24.Frame.atom z χ) = Real.cos χ := by
  have hb : legB z ≠ 0 := (legB_pos hz.1).ne'
  have hn : legB z * Arc24.Frame.atom z χ = Real.sin χ := by
    unfold Arc24.Frame.atom nu Arc24.Frame.U
    dsimp
    field_simp
  have he : 1 - (legB z)^2 * (Arc24.Frame.atom z χ)^2 = (Real.cos χ)^2 := by
    nlinarith only [congrArg (fun x : ℝ => x^2) hn, Real.sin_sq_add_cos_sq χ]
  rw [Reflection.eta, he, Real.sqrt_sq_eq_abs, abs_of_nonneg hc]

private theorem chi_range {z : ℝ} (hz : z ∈ Arc24.Joined.interval) :
    Arc24.Joined.χ z ∈ Icc (0:ℝ) (1/2) := by
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Arc24.Left.interval := ⟨hz.1,h⟩
    rw [Arc24.Joined.χ, Arc24.Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Arc24.Left.spec hl).1) 0
    change Arc24.Left.cell.P.Contains (Arc24.Left.selected z 0) at hh
    have hh' := GridInterval.contains_iff.mp hh
    norm_num [Arc24.Left.cell, GridInterval.scale] at hh'
    constructor <;> linarith only [hh'.1,hh'.2]
  · have hb : z ∈ Arc24.Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Arc24.Joined.χ, Arc24.Joined.of_right hb]
    have hh := (Arc24.Band.domain.mp (Arc24.Band.spec hb).1).1
    constructor <;> linarith only [hh.1,hh.2]

/-- S23's explicit terminal cosine, recovered from the selected S24
parameters. No unit condition on the intermediate reflected force is used. -/
theorem cos_eq {z : ℝ} (hz : z ∈ Arc24.Joined.interval) :
    Real.cos (Arc24.Joined.s z) =
      (legA z)^2 * Arc24.Frame.price z (Arc24.Joined.χ z) (Arc24.Joined.r z) -
      legA z * legB z * (u (Arc24.Joined.r z)).im +
      (legB z)^2 * (u (Arc24.Joined.r z)).re -
      (legA z)^2 * Reflection.eta (legB z) (Arc24.Frame.atom z (Arc24.Joined.χ z)) +
      (legA z)^3 * Arc24.Frame.atom z (Arc24.Joined.χ z) := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hr : Arc24.Joined.r z ∈ Icc (0:ℝ) 1 := by
    have hh := Arc24.OtherDisk.selected_short hz
    exact ⟨hh.1,hh.2.trans (by norm_num)⟩
  have hc : 0 ≤ Real.cos (Arc24.Joined.χ z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(chi_range hz).1, Real.pi_pos],
      by linarith only [(chi_range hz).2, Real.pi_gt_three]⟩
  rw [eta_eq hz' hc]
  have he := endpoint_relation hz' hr
  have hl : Arc24.Frame.price z (Arc24.Joined.χ z) (Arc24.Joined.r z) =
      Real.cos (Arc24.Joined.s z) + (legB z / legA z) *
        ((u (Arc24.Joined.r z)).im + Real.sin (Arc24.Joined.s z)) +
        Real.cos (Arc24.Joined.χ z) - legA z * Arc24.Frame.atom z (Arc24.Joined.χ z) := by
    simp [Arc24.Frame.price, weight, kappa, eta, Arc24.Frame.atom, Arc24.Frame.U,
      Arc24.Joined.s, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg]
  exact eliminate (legA_pos (by linarith only [hz'.2])).ne'
    (legs_sq hz'.1.le (by linarith only [hz'.2]))
    (by simpa only [Arc24.Joined.s, u, cis_re, Real.cos_neg] using he) hl

theorem sin_eq {z : ℝ} (hz : z ∈ Arc24.Joined.interval) :
    legA z * Real.sin (Arc24.Joined.s z) =
      legB z * (Real.cos (Arc24.Joined.s z) - Real.cos (Arc24.Joined.r z)) := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hh := Arc24.OtherDisk.selected_short hz
  exact endpoint_relation hz' ⟨hh.1,hh.2.trans (by norm_num)⟩

end
end Bellman.RightPilot.Arc23.PrefixAngle
