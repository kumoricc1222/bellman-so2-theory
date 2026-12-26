import Bellman.RightPilot.Bridge

open Bellman.SO2 Bellman.Specialization
open scoped ENNReal

namespace Bellman.RightPilot

/-- Real-valued exact solution, including an explicit witness and a comparison
against *every* rectifiable escape. No polygonality hypothesis on competitors. -/
structure Solves (z : ℝ) (γ : Curve) (L : ℝ) : Prop where
  rect : Rectifiable γ
  escapes : EscapesAt z γ
  positive : 0 < L
  value_eq : value z = L
  length_eq : (length γ).toReal = L
  lower : ∀ η : Curve, Rectifiable η → EscapesAt z η → L ≤ (length η).toReal

/-- Positivity matters here. An equality in ENNReal alone would not determine
a real formula at a nonpositive right hand side. -/
theorem of_attained {z L : ℝ} {γ : Curve} (hz : 0 < z) (hu : z ≤ 1/2)
    (he : EscapesAt z γ) (hl : length γ = optimum z)
    (hv : optimum z = ENNReal.ofReal L) : Solves z γ L := by
  have vp : 0 < value z := by
    rw [value, dif_pos ⟨hz, hu⟩, (triangle z hz hu).existence.2.1]
    exact div_pos (triangle z hz hu).pos (triangle z hz hu).existence.1
  have eq := value_eq_optimum_toReal hz hu
  have lp : 0 < L := by
    by_contra! hn
    rw [eq, hv, ENNReal.ofReal_of_nonpos hn, ENNReal.toReal_zero] at vp
    exact (lt_irrefl _) vp
  have e : (optimum z).toReal = L := by rw [hv, ENNReal.toReal_ofReal lp.le]
  refine ⟨?_, he, lp, eq.trans e, (congrArg ENNReal.toReal hl).trans e, ?_⟩
  · rw [Rectifiable, hl, hv]
    exact ENNReal.ofReal_ne_top
  · intro η hr h
    rw [← e]
    apply ENNReal.toReal_mono hr
    exact sInf_le ⟨η, h, hr, rfl⟩

theorem exact29 {z : ℝ} (h : S29.e28 ≤ z) (hu : z ≤ 1/2) :
    Solves z (S29.zPath z) (3 * Real.sqrt z / Real.sqrt (1 + 8*z)) := by
  obtain ⟨he, _, hl, _⟩ := S29.zPath_is_optimal h hu
  exact of_attained (by linarith only [h, S29.e28_spec.1.1]) hu he hl (S29.exact h hu)

theorem isosceles_endpoint : value (1/2) = 3 / Real.sqrt 10 := by
  have h : S29.e28 ≤ 1/2 := by linarith only [S29.e28_spec.1.2]
  rw [(exact29 h le_rfl).value_eq]
  rw [show (1 + 8 * (1/2 : ℝ)) = 5 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one, show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end Bellman.RightPilot
