import Bellman.RightPilot.Arc25.GlobalContinuity
import Bellman.RightPilot.Arc25.System
import Bellman.RightPilot.Arc25.Coordinates

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

private theorem third_coords {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    third z p q r =
      Real.cos r * (p+(legB z/legA z)*((1+p*legB z*Real.cos r)/height z r) - (pointB z p q).re) -
      Real.sin r * (q-(legB z/legA z)*p - (pointB z p q).im) := by
  have h : (pointD z p q r).re = 0 := rfl
  have hc : (pointC z p q r).re = p + (legB z / legA z) *
      ((1+p*legB z*Real.cos r)/height z r) := by
    simp only [pointC,pointP,Complex.add_re,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,terminal_y hz,h]
    ring
  have hd : (pointC z p q r).im = q - (legB z / legA z)*p := by
    simp only [pointC,pointP,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,h]
    ring
  simp only [third,dot,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
    Complex.sub_re,Complex.sub_im,hc,hd]
  ring

private theorem third_continuousOn {S : Set ℝ} {p q r : ℝ → ℝ}
    (hp : ContinuousOn p S) (hq : ContinuousOn q S) (hr : ContinuousOn r S)
    (hz : ∀ z ∈ S, z ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (fun z => third z (p z) (q z) (r z)) S := by
  intro z hzs
  have hz' := hz z hzs
  have ha := legA_pos (show z < 1 by linarith only [hz'.2])
  have hb := legB_pos hz'.1
  have ha2 := legA_sq (show z ≤ 1 by linarith only [hz'.2])
  have hb2 := legB_sq hz'.1.le
  have hg : 0 < (legA z)^2-(legB z)^2 := by rw [ha2,hb2]; linarith only [hz'.2]
  have hH : 0 < height z (r z) := by
    unfold height
    apply Real.sqrt_pos.2
    nlinarith only [Real.cos_sq_le_one (r z), hz'.1, hz'.2,
      mul_nonneg hz'.1.le (show 0 ≤ 1-(Real.cos (r z))^2 by linarith only [Real.cos_sq_le_one (r z)])]
  have hA : ContinuousWithinAt legA S z := by
    unfold legA
    exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.sub continuousWithinAt_id)
  have hB : ContinuousWithinAt legB S z := by
    unfold legB
    exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt continuousWithinAt_id
  have hpz := hp z hzs
  have hqz := hq z hzs
  have hrz := hr z hzs
  have hY : ContinuousWithinAt (fun x => by25 x (p x) (q x)) S z := by
    unfold by25
    exact (((hB.pow 2).sub hA).sub (((hA.pow 3).mul hpz)) |>.add
      (((hA.pow 2).mul hB).mul hqz)).div
      (hB.mul ((hA.pow 2).sub (hB.pow 2))) (mul_ne_zero hb.ne' hg.ne')
  have hBx : ContinuousWithinAt (fun x => (pointB x (p x) (q x)).re) S z := by
    change ContinuousWithinAt (fun x => (-1-legB x*by25 x (p x) (q x))/legA x) S z
    exact (continuousWithinAt_const.sub (hB.mul hY)).div hA ha.ne'
  have hBy : ContinuousWithinAt (fun x => (pointB x (p x) (q x)).im) S z := hY
  have hcos : ContinuousWithinAt (fun x => Real.cos (r x)) S z :=
    Real.continuous_cos.continuousAt.comp_continuousWithinAt hrz
  have hsin : ContinuousWithinAt (fun x => Real.sin (r x)) S z :=
    Real.continuous_sin.continuousAt.comp_continuousWithinAt hrz
  have hHt : ContinuousWithinAt (fun x => height x (r x)) S z := by
    unfold height
    exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.sub (continuousWithinAt_id.mul (hcos.pow 2)))
  have ht := hB.div hA ha.ne'
  have hcx : ContinuousWithinAt (fun x => p x+(legB x/legA x)*
      ((1+p x*legB x*Real.cos (r x))/height x (r x))) S z :=
    hpz.add (ht.mul ((continuousWithinAt_const.add ((hpz.mul hB).mul hcos)).div hHt hH.ne'))
  have hcy : ContinuousWithinAt (fun x => q x-(legB x/legA x)*p x) S z := hqz.sub (ht.mul hpz)
  have he : (fun x => third x (p x) (q x) (r x)) =ᶠ[nhdsWithin z S]
      (fun x => Real.cos (r x) * (p x+(legB x/legA x)*
        ((1+p x*legB x*Real.cos (r x))/height x (r x)) - (pointB x (p x) (q x)).re) -
        Real.sin (r x) * (q x-(legB x/legA x)*p x - (pointB x (p x) (q x)).im)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact third_coords (hz x hx)
  exact ((hcos.mul (hcx.sub hBx)).sub (hsin.mul (hcy.sub hBy))).congr_of_eventuallyEq he
    (third_coords hz')

namespace Atlas

theorem third_continuous :
    ContinuousOn (fun z => third z (selected z 0) (selected z 1) (selected z 2))
      (Icc (1709/10000 : ℝ) (119/500)) := by
  have hs (i : Fin 3) : ContinuousOn (fun z => selected z i) (Icc (1709/10000 : ℝ) (119/500)) :=
    (continuous_apply i).comp_continuousOn selected_continuous
  apply third_continuousOn (hs 0) (hs 1) (hs 2)
  intro z hz
  constructor <;> linarith only [hz.1,hz.2]

end Atlas
end
end Bellman.RightPilot.Arc25
