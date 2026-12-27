import Bellman.RightPilot.Arc23.Reflection
import Bellman.RightPilot.Arc24.PrefixEvent
import Bellman.RightPilot.Arc24.Unit
import Bellman.RightPilot.Arc24.Jumps

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc23.PrefixData
open Arc25 Arc24 Arc24.Frame Arc23.Reflection
noncomputable section

def L (z χ r : ℝ) := weight (legA z) (legB z) (legB z / legA z)
  (U χ) (u r) (u (endAngle z r))
def n (z χ : ℝ) := Arc25.nu (legB z) (U χ)
def y (_z _χ r : ℝ) := u r
def p (z χ r : ℝ) := y z χ r - (L z χ r * legB z) • v (legA z) (legB z)
def u₂ (z χ r : ℝ) := p z χ r - n z χ • Arc23.Reflection.j (legA z) (legB z)
def w (z χ r : ℝ) := u₂ z χ r - (L z χ r * legA z) • q (legA z) (legB z)

theorem p_eq_force (z χ r : ℝ) : p z χ r = Arc24.Prefix.force z χ r := by
  apply Complex.ext <;>
    simp only [p,y,L,Arc24.Prefix.force,v,vq,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

theorem u₂_eq_V (z χ r : ℝ) : u₂ z χ r = V z χ r := by
  rw [u₂,p_eq_force,Arc24.Prefix.force_eq]
  apply Complex.ext <;>
    simp only [n,V,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,Reflection.j,Arc25.j] <;> ring

theorem w_eq_W {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) : w z χ r = W z χ r := by
  have he : (L z χ r * legA z) • q (legA z) (legB z) =
      (Frame.price z χ r : ℂ) * qa (legA z) (legB z) := by
    apply Complex.ext <;> simp [L,Frame.price,q,qa,Complex.mul_re,Complex.mul_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  rw [w,u₂_eq_V,he]
  have hj := (Frame.jumps (χ := χ) hz hr).1
  linear_combination -hj

private theorem signs {z χ r : ℝ} (hz : z ∈ Ioo (1/5:ℝ) (1/4))
    (hχ : χ ∈ Ioo (0:ℝ) (1/3)) (hr : r ∈ Icc (0:ℝ) (1/5)) :
    0 < L z χ r ∧ 0 < n z χ := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,by linarith only [hr.2]⟩
  obtain ⟨_,_,he⟩ := endAngle_spec hz' hr'
  have ha : 0 < legA z := legA_pos (by linarith only [hz.2])
  have hb : 0 < legB z := legB_pos hz'.1
  have ha2 := legA_sq (by linarith only [hz.2] : z ≤ 1)
  have hb2 := legB_sq hz'.1.le
  have ha1 : legA z ≤ 1 := by nlinarith only [ha2,ha,hz'.1]
  have hb2' : 2/5 < legB z := by nlinarith only [hb2,hb,hz.1]
  have hba : legB z ≤ legA z := by nlinarith only [ha2,hb2,ha,hb,hz.2]
  have ht : 0 ≤ legB z / legA z := (div_pos hb ha).le
  have ht' : legB z / legA z ≤ 1 := (div_le_one ha).2 hba
  have hsinχ : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi hχ.1
    (by linarith only [hχ.2,Real.pi_gt_three])
  have hn : 0 < n z χ := by
    simpa [n,Arc25.nu,U] using div_pos hsinχ hb
  have hn' : n z χ < 5/6 := by
    have h := Real.sin_le hχ.1.le
    have h' : Real.sin χ / legB z < 5/6 := (div_lt_iff₀ hb).2 (by linarith only [h,hχ.2,hb2'])
    simpa [n,Arc25.nu,U] using h'
  have hcos : 17/18 ≤ Real.cos χ := by
    have h := Real.one_sub_sq_div_two_le_cos (x := χ)
    nlinarith only [h,hχ.1,hχ.2, mul_nonneg hχ.1.le (sub_nonneg.mpr hχ.2.le)]
  have hecos : 1/2 ≤ Real.cos (endAngle z r) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := endAngle z r)
    nlinarith only [h,he.1,he.2,hr.2,
      mul_nonneg he.1 (show 0 ≤ 1/5-endAngle z r by linarith only [he.2,hr.2])]
  have hesin : 0 ≤ Real.sin (endAngle z r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi he.1 (by linarith only [he.2,hr.2,Real.pi_gt_three])
  have hsr := Real.sin_le hr.1
  have hts : (legB z / legA z) * Real.sin r ≤ 1/5 := by
    calc
      _ ≤ (legB z / legA z) * (1/5) := mul_le_mul_of_nonneg_left (hsr.trans hr.2) ht
      _ ≤ 1/5 := by linarith only [ht']
  have hk : 0 ≤ Arc25.kappa (legB z / legA z) (u r) (u (endAngle z r)) := by
    simp only [Arc25.kappa,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
    linarith only [hecos, mul_nonneg ht hesin,hts]
  have hnu : legA z * n z χ < 5/6 := by
    calc
      _ ≤ n z χ := by nlinarith only [ha1,hn]
      _ < _ := hn'
  refine ⟨?_,hn⟩
  change 0 < Arc25.kappa _ _ _ + Arc25.eta (U χ) - legA z * n z χ
  have he : Arc25.eta (U χ) = Real.cos χ := by simp [Arc25.eta,U]
  rw [he]
  linarith only [hk,hcos,hnu]

/-- The signed S24 data on its left chart give three genuine unit jumps. -/
theorem on_left {z : ℝ} (hz : z ∈ Arc24.Left.interval)
    (hp : ‖Arc24.Prefix.force z (Arc24.Left.selected z 0) (Arc24.Left.selected z 1)‖ = 1) :
    let χ := Arc24.Left.selected z 0
    let r := Arc24.Left.selected z 1
    0 < (y z χ r).re ∧ 0 < L z χ r ∧ 0 < n z χ ∧
    ‖y z χ r‖ = 1 ∧ ‖p z χ r‖ = 1 ∧ ‖u₂ z χ r‖ = 1 ∧ ‖w z χ r‖ = 1 ∧
    p z χ r = Arc24.Prefix.force z χ r ∧ u₂ z χ r = V z χ r ∧ w z χ r = W z χ r := by
  dsimp only
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hd := Cell.domain_iff.mp (Arc24.Left.spec hz).1
  have hc := GridInterval.contains_iff.mp (hd 0)
  have hr := GridInterval.contains_iff.mp (hd 1)
  norm_num [Arc24.Left.cell,Cell.sides,GridInterval.scale] at hc hr
  have hχ : Arc24.Left.selected z 0 ∈ Ioo (0:ℝ) (1/3) :=
    ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  have hr' : Arc24.Left.selected z 1 ∈ Icc (0:ℝ) (1/5) :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hunit := (Arc24.Frame.force_iff_unit hz' (show Arc24.Left.selected z 1 ∈ Icc (0:ℝ) 1 from
    ⟨hr'.1,by linarith only [hr'.2]⟩)).mp
      ⟨(Arc24.Left.forces hz).1,(Arc24.Left.forces hz).2.1⟩
  have hy : ‖y z (Arc24.Left.selected z 0) (Arc24.Left.selected z 1)‖ = 1 := by
    unfold y u
    exact norm_cis _
  have hsg := signs (show z ∈ Ioo (1/5:ℝ) (1/4) from
    ⟨by linarith only [hz.1],by linarith only [hz.2]⟩) hχ hr'
  refine ⟨?_,hsg.1,hsg.2,hy,?_,?_,?_,p_eq_force _ _ _,u₂_eq_V _ _ _,w_eq_W hz' ⟨hr'.1,by linarith only [hr'.2]⟩⟩
  · simp only [y,u,cis_re,Real.cos_neg]
    have h := Real.one_sub_sq_div_two_le_cos (x := Arc24.Left.selected z 1)
    nlinarith only [h,hr'.1,hr'.2, mul_nonneg hr'.1 (sub_nonneg.mpr hr'.2)]
  · rw [p_eq_force]; exact hp
  · rw [u₂_eq_V]; exact hunit.2
  · rw [w_eq_W hz' ⟨hr'.1,by linarith only [hr'.2]⟩]; exact hunit.1

/-- At the unit-force event the preceding result supplies the reflected-ray input. -/
theorem at_event :
    let z := Arc24.Prefix.event
    let χ := Arc24.Joined.selected z 0
    let r := Arc24.Joined.selected z 1
    0 < (y z χ r).re ∧ 0 < L z χ r ∧ 0 < n z χ ∧
    ‖y z χ r‖ = 1 ∧ ‖p z χ r‖ = 1 ∧ ‖u₂ z χ r‖ = 1 ∧ ‖w z χ r‖ = 1 ∧
    p z χ r = Arc24.Prefix.force z χ r ∧ u₂ z χ r = V z χ r ∧ w z χ r = W z χ r := by
  have hz : Arc24.Prefix.event ∈ Arc24.Left.interval :=
    ⟨by linarith only [Arc24.Prefix.event_spec.1.1],
      by linarith only [Arc24.Prefix.event_spec.1.2]⟩
  have hp : ‖Arc24.Prefix.force Arc24.Prefix.event (Arc24.Left.selected Arc24.Prefix.event 0)
      (Arc24.Left.selected Arc24.Prefix.event 1)‖ = 1 := by
    have h := Arc24.Prefix.event_spec.2
    unfold Arc24.Prefix.G Arc24.Joined.χ Arc24.Joined.r at h
    rw [Arc24.Joined.of_left hz] at h
    unfold Arc24.Prefix.gap at h
    nlinarith only [h, norm_nonneg (Arc24.Prefix.force Arc24.Prefix.event
      (Arc24.Left.selected Arc24.Prefix.event 0) (Arc24.Left.selected Arc24.Prefix.event 1))]
  simpa only [Arc24.Joined.of_left hz] using on_left hz hp

end
end Bellman.RightPilot.Arc23.PrefixData
