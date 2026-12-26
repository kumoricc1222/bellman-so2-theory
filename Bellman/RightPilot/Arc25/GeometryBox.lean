import Bellman.RightPilot.Arc25.Geo
import Bellman.RightPilot.Arc25.Coordinates

open Set Bellman.SO2
open GridInterval
namespace Bellman.RightPilot.Arc25
noncomputable section
namespace GeoBox

def loQ (R : GridInterval) : ℚ := R.lo / (scale : ℚ)
def hiQ (R : GridInterval) : ℚ := R.hi / (scale : ℚ)
def span (L H : GridInterval) : GridInterval := ⟨L.lo,H.hi⟩
def crBox (R : GridInterval) := span (cosInterval (hiQ R)) (cosInterval (loQ R))
def srBox (R : GridInterval) := span (sinInterval (loQ R)) (sinInterval (hiQ R))

private theorem loQ_cast (R : GridInterval) : (loQ R : ℝ) = (R.lo : ℝ)/scale := by
  simp [loQ]
private theorem hiQ_cast (R : GridInterval) : (hiQ R : ℝ) = (R.hi : ℝ)/scale := by
  simp [hiQ]

private theorem span_sound {L H : GridInterval} {x y v : ℝ}
    (hl : L.Contains x) (hh : H.Contains y) (h1 : x ≤ v) (h2 : v ≤ y) :
    (span L H).Contains v := by
  rw [contains_iff] at hl hh ⊢
  exact ⟨hl.1.trans h1, h2.trans hh.2⟩

theorem trig_sound {R : GridInterval} {r : ℝ} (hr : R.Contains r)
    (hl : 0 ≤ R.lo) (hh : R.hi ≤ scale) :
    (crBox R).Contains (Real.cos r) ∧ (srBox R).Contains (Real.sin r) := by
  have hlow : 0 ≤ (loQ R : ℝ) := by
    rw [loQ_cast]; exact div_nonneg (by exact_mod_cast hl) grid_positive.le
  have hhigh : (hiQ R : ℝ) ≤ 1 := by
    rw [hiQ_cast]; apply (div_le_iff₀ grid_positive).2
    simpa only [one_mul] using (show (R.hi : ℝ) ≤ scale by exact_mod_cast hh)
  have hb := (contains_iff.mp hr)
  have h1 : (loQ R : ℝ) ≤ r := by rw [loQ_cast]; exact hb.1
  have h2 : r ≤ (hiQ R : ℝ) := by rw [hiQ_cast]; exact hb.2
  have hab : (loQ R : ℝ) ≤ (hiQ R : ℝ) := h1.trans h2
  have hlq : |loQ R| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · exact_mod_cast (show (-1:ℝ) ≤ (loQ R : ℝ) by linarith)
    · exact_mod_cast (show (loQ R : ℝ) ≤ 1 by linarith)
  have hhq : |hiQ R| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · exact_mod_cast (show (-1:ℝ) ≤ (hiQ R : ℝ) by linarith)
    · exact_mod_cast hhigh
  have hiπ : (hiQ R : ℝ) ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
  have hπ : (hiQ R : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcos := Real.strictAntiOn_cos.antitoneOn
  have hsin := Real.strictMonoOn_sin.monotoneOn
  have hca : Real.cos (hiQ R : ℝ) ≤ Real.cos r := hcos
    ⟨by linarith, by linarith⟩ ⟨by linarith, hπ⟩ h2
  have hcb : Real.cos r ≤ Real.cos (loQ R : ℝ) := hcos
    ⟨hlow, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  have hsa : Real.sin (loQ R : ℝ) ≤ Real.sin r := hsin
    ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ h1
  have hsb : Real.sin r ≤ Real.sin (hiQ R : ℝ) := hsin
    ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], hiπ⟩ h2
  exact ⟨span_sound (cosInterval_sound hhq) (cosInterval_sound hlq) hca hcb,
    span_sound (sinInterval_sound hlq) (sinInterval_sound hhq) hsa hsb⟩

def one := GridInterval.point 1
def zero := GridInterval.point 0
def aa (Z : GridInterval) := (one.sub Z).sqrt
def bb (Z : GridInterval) := Z.sqrt
def hh (Z R : GridInterval) := (one.sub (Z.mul ((crBox R).mul (crBox R)))).sqrt
def ss (Z R : GridInterval) :=
  ((bb Z).mul (hh Z R)).sub (((aa Z).mul (bb Z)).mul (crBox R))
def cc (Z R : GridInterval) :=
  ((aa Z).mul (hh Z R)).add (Z.mul (crBox R))
def tt (Z : GridInterval) := (bb Z).mul (aa Z).inv
def rr (Z : GridInterval) := (aa Z).inv
def byy (Z P Q : GridInterval) :=
  ((((Z.sub (aa Z)).sub ((((aa Z).mul (aa Z)).mul (aa Z)).mul P)).add
    ((((aa Z).mul (aa Z)).mul (bb Z)).mul Q)).mul
    (((bb Z).mul (one.sub ((GridInterval.point 2).mul Z))).inv))
def bxx (Z P Q : GridInterval) :=
  ((GridInterval.point (-1)).sub ((bb Z).mul (byy Z P Q))).mul (aa Z).inv
def dy (Z P Q R : GridInterval) :=
  Q.add ((P.mul (((aa Z).mul (ss Z R)).sub ((bb Z).mul (cc Z R))) |>.sub
    ((aa Z).mul (rr Z))).mul
    ((((aa Z).mul (cc Z R)).add ((bb Z).mul (ss Z R))).inv))
def cx (Z P Q R : GridInterval) :=
  P.sub ((tt Z).mul ((dy Z P Q R).sub Q))
def cy (Z P Q : GridInterval) := Q.sub ((tt Z).mul P)
def thirdBox (Z P Q R : GridInterval) :=
  ((crBox R).mul ((cx Z P Q R).sub (bxx Z P Q))).sub
    ((srBox R).mul ((cy Z P Q).sub (byy Z P Q)))
def fourthBox (Z P Q R : GridInterval) :=
  ((cc Z R).mul (zero.sub (cx Z P Q R))).sub
    ((ss Z R).mul ((dy Z P Q R).sub (cy Z P Q)))

def geometry (Z P Q R : GridInterval) : Geo :=
  ⟨aa Z, bb Z, ⟨P,Q⟩, ⟨bxx Z P Q,byy Z P Q⟩, ⟨zero,dy Z P Q R⟩,
    R,crBox R,srBox R,thirdBox Z P Q R,fourthBox Z P Q R⟩

def geometryCheck (Z P Q R : GridInterval) : Bool :=
  (decide (0 ≤ R.lo ∧ R.hi ≤ scale ∧ 0 < (aa Z).lo ∧
    0 < ((bb Z).mul (one.sub ((GridInterval.point 2).mul Z))).lo ∧
    0 < (((aa Z).mul (cc Z R)).add ((bb Z).mul (ss Z R))).lo)) &&
  sqrtCheck (one.sub Z) (aa Z) && sqrtCheck Z (bb Z) &&
  sqrtCheck (one.sub (Z.mul ((crBox R).mul (crBox R)))) (hh Z R)

private theorem by25_eq {z p q : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    by25 z p q =
      (z - legA z - legA z * legA z * legA z * p + legA z * legA z * legB z * q) /
        (legB z * (1 - 2*z)) := by
  unfold by25
  rw [legB_sq hz.1.le, legA_sq (show z ≤ 1 by linarith [hz.2])]
  congr 1
  · linear_combination -(legB z*q) * (legA_sq (show z ≤ 1 by linarith [hz.2]))
  · ring

private theorem dot_u (d : ℝ) (w : ℂ) :
    dot (u d) w = Real.cos d*w.re - Real.sin d*w.im := by
  simp [dot,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
  ring

private theorem center_re (z p q r : ℝ) :
    (pointC z p q r).re = p - (legB z / legA z) * ((pointD z p q r).im - q) := by
  simp only [pointC,pointP,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

private theorem center_im (z p q r : ℝ) :
    (pointC z p q r).im = q - (legB z / legA z)*p := by
  have hd : (pointD z p q r).re = 0 := rfl
  simp only [pointC,pointP,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hd]
  ring

/-- Soundness of the interval evaluation of S25's coordinates and segment lengths. -/
theorem geometry_sound {Z P Q R : GridInterval} {z p q r : ℝ}
    (hZ : Z.Contains z) (hP : P.Contains p) (hQ : Q.Contains q) (hR : R.Contains r)
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hv : geometryCheck Z P Q R = true) :
    (geometry Z P Q R).Contains z (pointP p q) (pointB z p q) (pointD z p q r) r
      (dot (u r) (pointC z p q r - pointB z p q))
      (dot (u (endAngle z r)) (pointD z p q r - pointC z p q r)) := by
  simp only [geometryCheck, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hl,hhR,ha0,hbg,hden⟩,ha⟩,hb⟩,hhs⟩
  have h1 : one.Contains (1:ℝ) := by simpa only [one,Rat.cast_one] using point_sound 1
  have h2 : (GridInterval.point 2).Contains (2:ℝ) := by
    simpa only [Rat.cast_ofNat] using point_sound 2
  have h0 : zero.Contains (0:ℝ) := by simpa only [zero,Rat.cast_zero] using point_sound 0
  have hm1 : (GridInterval.point (-1)).Contains (-1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using point_sound (-1)
  have hA : (aa Z).Contains (legA z) := by
    exact sqrt_sound (sub_sound h1 hZ) ha
  have hB : (bb Z).Contains (legB z) := sqrt_sound hZ hb
  obtain ⟨hcr,hsr⟩ := trig_sound hR hl hhR
  have hH : (hh Z R).Contains (height z r) := by
    simpa only [hh,height,pow_two] using
      (sqrt_sound (sub_sound h1 (mul_sound hZ (mul_sound hcr hcr))) hhs)
  have hS : (ss Z R).Contains (sinEnd z r) :=
    sub_sound (mul_sound hB hH) (mul_sound (mul_sound hA hB) hcr)
  have hC : (cc Z R).Contains (cosEnd z r) :=
    add_sound (mul_sound hA hH) (mul_sound hZ hcr)
  have ht : (tt Z).Contains (legB z / legA z) := by
    exact mul_sound hB (inv_sound hA ha0)
  have hρ : (rr Z).Contains (rad25 z) := by
    simpa only [rr,rad25,one_div] using inv_sound hA ha0
  have hg : (((bb Z).mul (one.sub ((GridInterval.point 2).mul Z)))).Contains
      (legB z * (1-2*z)) := mul_sound hB (sub_sound h1 (mul_sound h2 hZ))
  have hy : (byy Z P Q).Contains (by25 z p q) := by
    rw [by25_eq hz]
    exact mul_sound
      (add_sound (sub_sound (sub_sound hZ hA)
        (mul_sound (mul_sound (mul_sound hA hA) hA) hP))
        (mul_sound (mul_sound (mul_sound hA hA) hB) hQ))
      (inv_sound hg hbg)
  have hx : (bxx Z P Q).Contains (pointB z p q).re :=
    mul_sound (sub_sound hm1 (mul_sound hB hy)) (inv_sound hA ha0)
  have hdy : (dy Z P Q R).Contains (pointD z p q r).im :=
    add_sound hQ (mul_sound
      (sub_sound (mul_sound hP (sub_sound (mul_sound hA hS) (mul_sound hB hC)))
        (mul_sound hA hρ))
      (inv_sound (add_sound (mul_sound hA hC) (mul_sound hB hS)) hden))
  have hcx : (cx Z P Q R).Contains (pointC z p q r).re := by
    rw [center_re]
    exact sub_sound hP (mul_sound ht (sub_sound hdy hQ))
  have hcy : (cy Z P Q).Contains (pointC z p q r).im := by
    rw [center_im]
    exact sub_sound hQ (mul_sound ht hP)
  have hthird : (thirdBox Z P Q R).Contains (dot (u r) (pointC z p q r - pointB z p q)) := by
    rw [dot_u]
    exact sub_sound (mul_sound hcr (sub_sound hcx hx))
      (mul_sound hsr (sub_sound hcy hy))
  have hfourth : (fourthBox Z P Q R).Contains
      (dot (u (endAngle z r)) (pointD z p q r - pointC z p q r)) := by
    rw [dot_u, (endAngle_spec hz hr).1, (endAngle_spec hz hr).2.1]
    exact sub_sound (mul_sound hC (sub_sound h0 hcx))
      (mul_sound hS (sub_sound hdy hcy))
  exact ⟨hA,hB,⟨hP,hQ⟩,⟨hx,hy⟩,⟨h0,hdy⟩,hR,hcr,hsr,hthird,hfourth⟩

end GeoBox
end
end Bellman.RightPilot.Arc25
