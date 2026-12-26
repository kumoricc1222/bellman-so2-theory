import Bellman.RightPilot.Arc24.AngleBox
import Bellman.RightPilot.Arc24.Collapse

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
noncomputable section

/-- The common parent boxes give a sharper upper bound for the incoming angle. -/
private theorem angle_tight {p q : ℝ}
    (pLo : -(72724/100000:ℝ) ≤ p) (pHi : p ≤ -(72628/100000:ℝ))
    (qLo : -(23240/100000:ℝ) ≤ q) (qHi : q ≤ -(23160/100000:ℝ)) :
    incomingAngle p q ∈ Icc (3/10:ℝ) (313/1000) := by
  have hlo := (angle_bounds pLo pHi qLo qHi).1
  let L := Real.sqrt (p*p+q*q)
  have hp : 0 ≤ -p := by linarith only [pHi]
  have hL : 0 < L := Real.sqrt_pos.2 (by
    have hp' : p < 0 := by linarith only [pHi]
    nlinarith only [sq_pos_of_neg hp', sq_nonneg q])
  have hL2 : L^2 = p^2+q^2 := by
    dsimp [L]
    rw [Real.sq_sqrt (by nlinarith only [sq_nonneg p, sq_nonneg q])]
    ring
  have hpMin : (72628/100000:ℝ)^2 ≤ p^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ -p-72628/100000 by linarith only [pHi])
      (show 0 ≤ -p+72628/100000 by linarith only [pHi])]
  have hqMax : q^2 ≤ (23240/100000:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ q+23240/100000 by linarith only [qLo])
      (show 0 ≤ 23240/100000-q by linarith only [qHi])]
  have hsq : ((119/125:ℝ)*L)^2 ≤ (-p)^2 := by
    nlinarith only [hL2,hpMin,hqMax]
  have h' : (119/125:ℝ) ≤ -p/L := (le_div_iff₀ hL).2
    ((sq_le_sq₀ (mul_nonneg (by norm_num) hL.le) hp).mp hsq)
  have hc : Real.cos (313/1000:ℝ) ≤ 119/125 := by
    have hx : |(313/1000:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      norm_num
    have hh := (abs_le.mp (Real.cos_bound hx)).2
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 313/1000)] at hh
    norm_num at hh
    linarith only [hh]
  have hu : Real.arccos (-p/L) ≤ 313/1000 := by
    rw [← Real.arccos_cos (by norm_num : (0:ℝ) ≤ 313/1000)
      (by linarith [Real.pi_gt_three] : (313/1000:ℝ) ≤ Real.pi)]
    exact Real.arccos_le_arccos (hc.trans h')
  exact ⟨hlo, hu⟩

/-- Bounds at the contact bracket, valid at the shared endpoint of the
parent cells as well. -/
theorem selected_contact_bounds {z : ℝ} (lo : 213/1000 ≤ z) (hi : z ≤ 1707/8000) :
    incomingAngle (Arc25.Atlas.selected z 0) (Arc25.Atlas.selected z 1) ∈
      Icc (3/10:ℝ) (313/1000) ∧
    Arc25.Atlas.selected z 2 ∈ Icc (1591/10000:ℝ) (1627/10000) := by
  have bounds {c : Arc25.Cell} (hc : c ∈ Arc25.Atlas.cells) (hz : c.Z.Contains z)
      (hp : -(72724/100000:ℝ) ≤ (c.P.lo:ℝ)/(GridInterval.scale:ℝ) ∧
        (c.P.hi:ℝ)/(GridInterval.scale:ℝ) ≤ -(72628/100000:ℝ))
      (hq : -(23240/100000:ℝ) ≤ (c.Q.lo:ℝ)/(GridInterval.scale:ℝ) ∧
        (c.Q.hi:ℝ)/(GridInterval.scale:ℝ) ≤ -(23160/100000:ℝ))
      (hr : (1591/10000:ℝ) ≤ (c.R.lo:ℝ)/(GridInterval.scale:ℝ) ∧
        (c.R.hi:ℝ)/(GridInterval.scale:ℝ) ≤ 1627/10000) :
      incomingAngle (Arc25.Atlas.selected z 0) (Arc25.Atlas.selected z 1) ∈
        Icc (3/10:ℝ) (313/1000) ∧
      Arc25.Atlas.selected z 2 ∈ Icc (1591/10000:ℝ) (1627/10000) := by
    have h := (Arc25.Atlas.selected_mem hc hz).1
    have hp' := GridInterval.contains_iff.mp h.2.1
    have hq' := GridInterval.contains_iff.mp h.2.2.1
    have hr' := GridInterval.contains_iff.mp h.2.2.2
    exact ⟨angle_tight (hp.1.trans hp'.1) (hp'.2.trans hp.2)
      (hq.1.trans hq'.1) (hq'.2.trans hq.2), ⟨hr.1.trans hr'.1, hr'.2.trans hr.2⟩⟩
  rcases le_total z (8521/40000:ℝ) with h|h
  · apply bounds (c := Arc25.Atlas.cell90) (by simp [Arc25.Atlas.cells])
    · rw [GridInterval.contains_iff]
      norm_num [Arc25.Atlas.cell90, GridInterval.scale]
      constructor <;> linarith only [lo,h]
    · norm_num [Arc25.Atlas.cell90, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell90, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell90, GridInterval.scale]
  · apply bounds (c := Arc25.Atlas.cell91) (by simp [Arc25.Atlas.cells])
    · rw [GridInterval.contains_iff]
      norm_num [Arc25.Atlas.cell91, GridInterval.scale]
      constructor <;> linarith only [h,hi]
    · norm_num [Arc25.Atlas.cell91, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell91, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell91, GridInterval.scale]

end
end Bellman.RightPilot.Arc24
