import Bellman.RightPilot.Continue25.ContactEquality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24

/-- A rational enclosure for the angle of a vector in the third quadrant. -/
theorem angle_bounds {p q : ℝ}
    (pLo : -(72724/100000:ℝ) ≤ p) (pHi : p ≤ -(72628/100000:ℝ))
    (qLo : -(23240/100000:ℝ) ≤ q) (qHi : q ≤ -(23160/100000:ℝ)) :
    Real.arccos (-p / Real.sqrt (p*p+q*q)) ∈ Icc (3/10:ℝ) (8/25) := by
  let L := Real.sqrt (p*p+q*q)
  have hp : 0 ≤ -p := by linarith only [pHi]
  have hL : 0 < L := Real.sqrt_pos.2 (by
    have hp' : p < 0 := by linarith only [pHi]
    nlinarith only [sq_pos_of_neg hp', sq_nonneg q])
  have hL2 : L^2 = p^2+q^2 := by
    dsimp [L]
    rw [Real.sq_sqrt (by nlinarith only [sq_nonneg p, sq_nonneg q])]
    ring
  have hpMax : p^2 ≤ (72724/100000:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ p+72724/100000 by linarith only [pLo])
      (show 0 ≤ 72724/100000-p by linarith only [pHi])]
  have hpMin : (72628/100000:ℝ)^2 ≤ p^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ -p-72628/100000 by linarith only [pHi])
      (show 0 ≤ -p+72628/100000 by linarith only [pHi])]
  have hqMax : q^2 ≤ (23240/100000:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ q+23240/100000 by linarith only [qLo])
      (show 0 ≤ 23240/100000-q by linarith only [qHi])]
  have hqMin : (23160/100000:ℝ)^2 ≤ q^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ -q-23160/100000 by linarith only [qHi])
      (show 0 ≤ -q+23160/100000 by linarith only [qHi])]
  have hlo : -p / L ≤ Real.cos (3/10) := by
    have hsq : (-p)^2 ≤ ((191/200:ℝ)*L)^2 := by
      nlinarith only [hL2,hpMax,hqMin]
    have h := (sq_le_sq₀ hp (mul_nonneg (by norm_num) hL.le)).mp hsq
    have h' : -p / L ≤ (191/200:ℝ) := (div_le_iff₀ hL).2 h
    have hc := Real.one_sub_sq_div_two_le_cos (x := (3/10:ℝ))
    linarith only [h',hc]
  have hhi : Real.cos (8/25) ≤ -p / L := by
    let t := Real.sqrt ((8/25:ℝ)^2+1)
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t^2 = (8/25:ℝ)^2+1 := Real.sq_sqrt (by positivity)
    have hsq : L^2 ≤ ((-p)*t)^2 := by
      rw [mul_pow, ht2]
      nlinarith only [hL2,hpMin,hqMax]
    have h := (sq_le_sq₀ hL.le (mul_nonneg hp ht.le)).mp hsq
    have h' : 1 / t ≤ -p / L := (div_le_div_iff₀ ht hL).2 (by simpa using h)
    exact (Real.cos_le_one_div_sqrt_sq_add_one (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])).trans h'
  change Real.arccos (-p/L) ∈ Icc _ _
  constructor
  · rw [← Real.arccos_cos (by norm_num : (0:ℝ) ≤ 3/10)
      (by linarith [Real.pi_gt_three] : (3/10:ℝ) ≤ Real.pi)]
    exact Real.arccos_le_arccos hlo
  · rw [← Real.arccos_cos (by norm_num : (0:ℝ) ≤ 8/25)
      (by linarith [Real.pi_gt_three] : (8/25:ℝ) ≤ Real.pi)]
    exact Real.arccos_le_arccos hhi

/-- The two atlas cells meeting the terminal bracket give the same angle box. -/
theorem selected_angle_bounds {z : ℝ} (lo : 213/1000 ≤ z) (hi : z ≤ 1707/8000) :
    Real.arccos (-(Arc25.Atlas.selected z 0) /
      Real.sqrt (Arc25.Atlas.selected z 0 * Arc25.Atlas.selected z 0 +
        Arc25.Atlas.selected z 1 * Arc25.Atlas.selected z 1)) ∈ Icc (3/10:ℝ) (8/25) := by
  have bounds {c : Arc25.Cell} (hc : c ∈ Arc25.Atlas.cells) (hz : c.Z.Contains z)
      (hp : -(72724/100000:ℝ) ≤ (c.P.lo:ℝ)/(GridInterval.scale:ℝ) ∧
        (c.P.hi:ℝ)/(GridInterval.scale:ℝ) ≤ -(72628/100000:ℝ))
      (hq : -(23240/100000:ℝ) ≤ (c.Q.lo:ℝ)/(GridInterval.scale:ℝ) ∧
        (c.Q.hi:ℝ)/(GridInterval.scale:ℝ) ≤ -(23160/100000:ℝ)) :
      Real.arccos (-(Arc25.Atlas.selected z 0) /
        Real.sqrt (Arc25.Atlas.selected z 0 * Arc25.Atlas.selected z 0 +
          Arc25.Atlas.selected z 1 * Arc25.Atlas.selected z 1)) ∈ Icc (3/10:ℝ) (8/25) := by
    have h := (Arc25.Atlas.selected_mem hc hz).1
    have hp' := GridInterval.contains_iff.mp h.2.1
    have hq' := GridInterval.contains_iff.mp h.2.2.1
    exact angle_bounds (hp.1.trans hp'.1) (hp'.2.trans hp.2)
      (hq.1.trans hq'.1) (hq'.2.trans hq.2)
  rcases le_total z (8521/40000:ℝ) with h|h
  · apply bounds (c := Arc25.Atlas.cell90) (by simp [Arc25.Atlas.cells])
    · rw [GridInterval.contains_iff]
      norm_num [Arc25.Atlas.cell90, GridInterval.scale]
      constructor <;> linarith only [lo,h]
    · norm_num [Arc25.Atlas.cell90, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell90, GridInterval.scale]
  · apply bounds (c := Arc25.Atlas.cell91) (by simp [Arc25.Atlas.cells])
    · rw [GridInterval.contains_iff]
      norm_num [Arc25.Atlas.cell91, GridInterval.scale]
      constructor <;> linarith only [h,hi]
    · norm_num [Arc25.Atlas.cell91, GridInterval.scale]
    · norm_num [Arc25.Atlas.cell91, GridInterval.scale]

end Bellman.RightPilot.Arc24
