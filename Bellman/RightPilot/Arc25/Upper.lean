import Bellman.RightPilot.Arc25.Coordinates
import Bellman.RightPilot.Arc25.Length

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- The three real root equations, with the last two packed in ℂ. -/
structure Root (z p q r : ℝ) : Prop where
  contact : dot (n r) (pointB z p q - pointC z p q r) = rad25 z
  gradient : stationary z (pointP p q) (pointB z p q) r (endAngle z r)

def third (z p q r : ℝ) := dot (u r) (pointC z p q r - pointB z p q)

def fourth (z p q r : ℝ) :=
  dot (u (endAngle z r)) (pointD z p q r - pointC z p q r)

def candidate (z p q r : ℝ) : Curve :=
  (path z (pointP p q) (pointB z p q) (pointC z p q r) (pointD z p q r)
    (rad25 z) r (endAngle z r)).toContinuousMap

def total (z p q r : ℝ) :=
  S28.radius z * mass z (pointP p q) r (endAngle z r)

theorem endpoint_equation {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    (u (endAngle z r)).im = legB z / legA z * ((u r).re - (u (endAngle z r)).re) := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  have h := (legA_pos (by linarith only [hz.2] : z < 1)).ne'
  simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,cosEnd,sinEnd]
  field_simp
  linear_combination legB z * Real.cos r * (legA_sq (by linarith only [hz.2] : z ≤ 1))

theorem candidate_upper {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (root : Root z p q r)
    (h₃ : 0 ≤ third z p q r) (h₄ : 0 ≤ fourth z p q r)
    (m : Margins z (pointP p q) (pointB z p q) (pointD z p q r) r) :
    Rectifiable (candidate z p q r) ∧ EscapesAt z (candidate z p q r) ∧
    length (candidate z p q r) = ENNReal.ofReal (total z p q r) ∧
    (length (candidate z p q r)).toReal = total z p q r := by
  have h : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,by linarith only [hz.2]⟩
  have c := coordinates_contacts hz hr root.contact
  have hs := (endAngle_spec hz hr).2.2
  have ht : 0 ≤ rad25 z := one_div_nonneg.mpr (legA_pos h.2).le
  have eq := len_eq_mass hz c h₃ h₄ (endpoint_equation hz hr) root.gradient
  have ln : length (candidate z p q r) = ENNReal.ofReal (total z p q r) := by
    rw [candidate,path_length (Ioo_subset_Icc_self h) _ _ _ _ ht hs.2,eq,total]
  refine ⟨?_,escapes h c hs.1 hs.2 hr.2 m,ln,?_⟩
  · rw [Rectifiable,ln]
    exact ENNReal.ofReal_ne_top
  · rw [ln,ENNReal.toReal_ofReal]
    unfold total
    rw [← eq]
    have hdiff := sub_nonneg.mpr hs.2
    exact mul_nonneg (radius_nonneg _) (by unfold len; positivity)

end
end Bellman.RightPilot.Arc25
