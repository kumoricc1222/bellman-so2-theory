import Bellman.RightPilot.Arc23.Junction
import Bellman.RightPilot.Arc23.Sector
import Bellman.RightPilot.Arc24.ExactLow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Set Real Bellman.SO2
namespace Bellman.RightPilot.Arc23
open Arc24 Reflection
noncomputable section

def startAngle (a b : ℝ) := Real.arctan (-(ur a b).im / (ur a b).re)
def finishAngle (a b : ℝ) := Real.arctan (ss a b / cs a b)

/-- S23 formula in physical units. This definition by itself makes no
optimality claim in the interior of the three-atom chart. -/
def expression (z : ℝ) :=
  let a := legA z
  let b := legB z
  a*b*(lam a b + nu a b + mu a b + (startAngle a b - finishAngle a b)/a)

local notation "z₀" => Prefix.event
local notation "a₀" => legA z₀
local notation "b₀" => legB z₀

theorem start_at_event : startAngle a₀ b₀ = Joined.r z₀ := by
  have h : Joined.r z₀ ∈ Icc (0:ℝ) (1/4) := OtherDisk.selected_short Prefix.event_mem
  unfold startAngle
  rw [← identified.1]
  simp only [PrefixData.y,Arc25.u,cis_im,cis_re,Real.cos_neg,Real.sin_neg,neg_neg,
    ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith only [h.1,Real.pi_pos])
    (by linarith only [h.2,Real.pi_gt_three])

theorem finish_at_event : finishAngle a₀ b₀ = Joined.s z₀ := by
  obtain ⟨hy,hl,hn,_⟩ := identified
  have he : cs a₀ b₀ = Real.cos (Joined.s z₀) := by
    unfold cs
    rw [← hl,← hn,← hy]
    exact (PrefixAngle.cos_eq Prefix.event_mem).symm
  obtain ⟨hl',hs,hr⟩ := Tail.window Prefix.event_mem
  have hu : Joined.s z₀ < Real.pi/2 :=
    lt_trans (hs.trans hr) ((OtherDisk.selected_short Prefix.event_mem).2.trans_lt
      (by linarith only [Real.pi_gt_three]))
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hl' (by linarith only [hu,Real.pi_pos])
  have hss : ss a₀ b₀ = Real.sin (Joined.s z₀) := by
    unfold ss
    rw [he,show 1-Real.cos (Joined.s z₀)^2 = Real.sin (Joined.s z₀)^2 by
      linarith only [Real.sin_sq_add_cos_sq (Joined.s z₀)], Real.sqrt_sq hsin]
  rw [finishAngle,hss,he,← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith only [hl',Real.pi_pos]) hu

theorem expression_eq : expression z₀ = Joined.value z₀ := by
  simp only [expression, start_at_event, finish_at_event, Joined.value, mass_at_event]
  rfl

/-- The S23 expression equals the optimum at contact. The S24 curve
realizes this value. -/
theorem solves_at_event :
    Solves z₀ (Joined.candidate z₀).toContinuousMap (expression z₀) := by
  rw [expression_eq]
  exact Joined.optimal_from_event le_rfl Prefix.event_lt_contact.le

end
end Bellman.RightPilot.Arc23
