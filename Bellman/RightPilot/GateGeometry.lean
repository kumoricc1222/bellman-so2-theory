import Mathlib

namespace Bellman.RightPilot.Gate

/-- The coefficient of label 0 in S26 aeSource. -/
noncomputable def firstCoefficient (z : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  w 0 + Real.sqrt (1 - z) * w 2 - w 3

noncomputable def firstWeights : Fin 5 → ℝ :=
  ![(160360019943733117860000 / 166786569278611246325929 : ℝ),
    (96950513568328187955000 / 166786569278611246325929 : ℝ),
    (92251586987817454230000 / 166786569278611246325929 : ℝ),
    (82117869610487962350000 / 166786569278611246325929 : ℝ),
    (16897749464728615012812832411063019201975217 / 33357313855722249265185800000000000000000000 : ℝ)]

/-- A uniform bound on that label's squared norm for the first large rectangle.
The direction may be any unit complex number. This checks only one label. -/
theorem first_rectangle_label (z : ℝ) (n : ℂ) (hz : 6 / 25 ≤ z)
    (hz' : z ≤ 1) (hn : ‖n‖ = 1) :
    ‖firstCoefficient z firstWeights • n‖ ^ 2 < 1 := by
  have ha : Real.sqrt (1-z) ≤ 7/8 := by
    have hs := Real.sq_sqrt (sub_nonneg.mpr hz')
    have hp := Real.sqrt_nonneg (1-z)
    nlinarith
  have hb := Real.sqrt_nonneg (1-z)
  have hc : -1 < firstCoefficient z firstWeights ∧
      firstCoefficient z firstWeights < 1 := by
    dsimp [firstCoefficient, firstWeights]
    constructor <;> linarith
  rw [norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
  nlinarith [hc.1, hc.2]

end Bellman.RightPilot.Gate
