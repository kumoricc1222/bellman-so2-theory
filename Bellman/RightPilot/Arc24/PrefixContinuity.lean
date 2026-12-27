import Bellman.RightPilot.Arc24.Prefix
import Bellman.RightPilot.Arc24.Candidate

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Prefix
open Arc25 Frame
noncomputable section

def G (z : ℝ) := gap z (Joined.χ z) (Joined.r z)

private theorem cosEnd_pos {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) : 0 < cosEnd z r := by
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hr.1, Real.pi_pos], by linarith only [hr.2, Real.pi_gt_three]⟩
  have hh : 0 < height z r := by
    apply Real.sqrt_pos.mpr
    have := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one r) hz.1.le
    linarith only [this, hz.2]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (legA_pos (by linarith only [hz.2])) hh) (mul_nonneg hz.1.le hc)

private theorem gap_scalar (z χ r : ℝ) :
    gap z χ r =
      let w := Real.cos (endAngle z r) + (legB z / legA z) *
        (-Real.sin r + Real.sin (endAngle z r)) + Real.cos χ -
        legA z * (Real.sin χ / legB z)
      (Real.cos r - w * (legB z)^2)^2 +
        (-Real.sin r - w * (legA z * legB z))^2 - 1 := by
  rw [gap, Complex.sq_norm, Complex.normSq_apply]
  simp only [force, weight, kappa, eta, nu, U, u, cis_re, cis_im,
    Real.cos_neg, Real.sin_neg, vq, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem gap_continuousAt {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => gap x.1 x.2.1 x.2.2) (z,χ,r) := by
  have ha : legA z ≠ 0 := (legA_pos (by linarith only [hz.2])).ne'
  have hb : legB z ≠ 0 := (legB_pos hz.1).ne'
  have he : cosEnd z r ≠ 0 := (cosEnd_pos hz hr).ne'
  have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ => endAngle x.1 x.2.2) (z,χ,r) := by
    unfold endAngle
    have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => sinEnd x.1 x.2.2) (z,χ,r) := by
      unfold sinEnd height legA legB
      fun_prop
    have h2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => cosEnd x.1 x.2.2) (z,χ,r) := by
      unfold cosEnd height legA
      fun_prop
    exact Real.continuousAt_arctan.comp_of_eq (h1.div h2 he) rfl
  simp_rw [gap_scalar]
  have hA : ContinuousAt (fun x : ℝ × ℝ × ℝ => legA x.1) (z,χ,r) := by
    unfold legA
    fun_prop
  have hB : ContinuousAt (fun x : ℝ × ℝ × ℝ => legB x.1) (z,χ,r) := by
    unfold legB
    fun_prop
  have hcs : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.cos (endAngle x.1 x.2.2)) (z,χ,r) :=
    Real.continuous_cos.continuousAt.comp hc
  have hss : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.sin (endAngle x.1 x.2.2)) (z,χ,r) :=
    Real.continuous_sin.continuousAt.comp hc
  have hcr : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.cos x.2.2) (z,χ,r) := by fun_prop
  have hsr : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.sin x.2.2) (z,χ,r) := by fun_prop
  have hcx : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.cos x.2.1) (z,χ,r) := by fun_prop
  have hsx : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.sin x.2.1) (z,χ,r) := by fun_prop
  have hw := ((hcs.add ((hB.div hA ha).mul (hsr.neg.add hss))).add hcx).sub
    (hA.mul (hsx.div hB hb))
  exact (((hcr.sub (hw.mul (hB.pow 2))).pow 2).add
    ((hsr.neg.sub (hw.mul (hA.mul hB))).pow 2)).sub continuousAt_const

private theorem compose_three {S : Set ℝ} {a b : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ S, ContinuousAt f (z,a z,b z))
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => f (z,a z,b z)) S := by
  intro z h
  have hh : ContinuousWithinAt (fun x => (x, a x, b x)) S z :=
    continuousWithinAt_id.prodMk ((ha z h).prodMk (hb z h))
  exact (hf z h).comp_continuousWithinAt_of_eq (f := fun x : ℝ => (x,a x,b x)) hh rfl

theorem G_continuous : ContinuousOn G Joined.interval := by
  have ha : ContinuousOn (fun z => Joined.selected z 0) Joined.interval :=
    (continuous_apply 0).comp_continuousOn Joined.continuous
  have hb : ContinuousOn (fun z => Joined.selected z 1) Joined.interval :=
    (continuous_apply 1).comp_continuousOn Joined.continuous
  have hf : ∀ z ∈ Joined.interval,
      ContinuousAt (fun x : ℝ × ℝ × ℝ => gap x.1 x.2.1 x.2.2)
        (z, Joined.selected z 0, Joined.selected z 1) := by
    intro z hz
    exact gap_continuousAt (Joined.ranges hz).1 (Joined.ranges hz).2
  simpa only [G, Joined.χ, Joined.r] using (compose_three hf ha hb)

/-- A continuous strictly decreasing function with opposite endpoint signs has
exactly one zero on the closed interval. -/
theorem unique_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictAntiOn f (Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) : ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hf ⟨hb,ha⟩
  refine ⟨x,⟨hx,he⟩,?_⟩
  intro y hy
  exact hm.injOn hy.1 hx (hy.2.trans he.symm)

theorem G_unique_zero {a b : ℝ} (hab : a ≤ b)
    (hs : Icc a b ⊆ Joined.interval) (hm : StrictAntiOn G (Icc a b))
    (ha : 0 ≤ G a) (hb : G b ≤ 0) : ∃! x, x ∈ Icc a b ∧ G x = 0 :=
  unique_zero hab (G_continuous.mono hs) hm ha hb

end
end Bellman.RightPilot.Arc24.Prefix
