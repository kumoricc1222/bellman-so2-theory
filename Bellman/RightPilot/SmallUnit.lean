import Bellman.RightPilot.SmallMasks
import Bellman.RightPilot.ColumnIdentity

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

theorem small_t {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    legA z * (lam1 z y + lam2 z y) + nu z y =
      legB z * (legA z*y+d z)/A0 z y + legA z * eta z y := by
  have ha := (legA_pos hz.2).ne'
  have hA := (A0_pos hz.1 hz.2.le y).ne'
  have hab := legs_sq hz.1.le hz.2.le
  have hb := legB_sq hz.1.le
  unfold lam1 lam2
  rw [mul_add, mul_div_cancel₀ _ ha]
  have he : (legA z * legB z * y + legB z * d z) / A0 z y =
      legB z * (legA z*y+d z) / A0 z y := by ring
  rw [he]
  linear_combination -nu z y * hab + nu z y * hb

theorem small_columns_1792 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (w : Fin 5 → ℝ) (h1 : w 1 = w 2) (h3 : w 3 = w 4) :
    (∑ i : Fin 5, w i • columns z 0 1792 i) =
      (⟨w 3 - legA z * (legA z * w 0 + w 1),
          -(legB z * (legA z * w 0 + w 1))⟩ : ℂ) := by
  have ha := legs_sq hz.1.le hz.2.le
  have hb := legB_sq hz.1.le
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, ← h1, ← h3] <;>
    nlinarith only [ha, hb, congrArg (fun x : ℝ => w 0 * x) ha,
      congrArg (fun x : ℝ => w 0 * x) hb]

theorem small_norm_1792 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hu : z < 3/4) :
    ‖aePrefixForce z 0 1 (small z 0) 1792‖ ^ 2 = 1 := by
  let y := yRoot z
  have h1 : small z 0 1 = small z 0 2 := by simp [small]
  have h3 : small z 0 3 = small z 0 4 := by simp [small]
  rw [prefix_columns hz, small_columns_1792 hz _ h1 h3]
  have hb := legB_sq hz.1.le
  have ha := legs_sq hz.1.le hz.2.le
  have hA := (A0_pos hz.1 hz.2.le y).ne'
  have hAA := A0_sq hz.1.le y
  have he : eta z y = (legA z*d z - (legB z)^2*y)/(legB z * A0 z y) := by
    rw [hb]
    rfl
  have hAA' : (A0 z y)^2 = (d z)^2 + (legB z)^2*y^2 := by
    rw [hb, hAA]
    ring
  have ht : legA z * (lam1 z y + lam2 z y) + nu z y =
      legB z * (legA z*y+d z)/A0 z y + legA z * eta z y := small_t hz y
  have hn := small_unit_scalar (legA z) (legB z) y (d z) (A0 z y) (eta z y)
    (legA z*(lam1 z y+lam2 z y)+nu z y) ha (legB_pos hz.1).ne' hA hAA' he ht
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [small, y, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [y] at hn
  nlinarith only [hn]

theorem small_norm_31 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hu : z < 3/4) :
    ‖aePrefixForce z 0 1 (small z 0) 31‖ ^ 2 = 1 := by
  rw [small_mask_zero_complement z hz 1 _ (by simp [small]) (by simp [small]), norm_neg]
  exact small_norm_1792 hz hu

theorem small_re_scalar (a b y d A e t : ℝ)
    (hab : a^2 + b^2 = 1) (hb : b ≠ 0) (hA : A ≠ 0)
    (he : e = (a*d-b^2*y)/(b*A))
    (ht : t = b*(a*y+d)/A+a*e) : e-a*t = -(b*y/A) := by
  rw [ht]
  calc
    e - a * (b*(a*y+d)/A+a*e) = ((1-a^2)*e*A - a*b*(a*y+d))/A := by
      field_simp [hA]
      ring
    _ = -(b*y/A) := by
      rw [show 1-a^2=b^2 by linarith only [hab], he]
      field_simp [hb, hA]
      linear_combination -(b^2*y*A^2) * hab

theorem small_prefix_1536 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    aePrefixForce z 0 1 (small z 0) 1536 =
      aePrefixForce z 0 1 (small z 0) 1792 - (lam2 z (yRoot z) : ℂ) := by
  rw [prefix_columns hz, prefix_columns hz]
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, lam2] <;> ring

theorem small_real_1792 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (aePrefixForce z 0 1 (small z 0) 1792).re =
      -(legB z * yRoot z / A0 z (yRoot z)) := by
  have ha := legs_sq hz.1.le hz.2.le
  have hb := legB_sq hz.1.le
  have hA := (A0_pos hz.1 hz.2.le (yRoot z)).ne'
  have ht := small_t hz (yRoot z)
  have he : eta z (yRoot z) =
      (legA z * d z - (legB z)^2 * yRoot z) / (legB z * A0 z (yRoot z)) := by
    rw [hb]
    rfl
  have hh := small_re_scalar (legA z) (legB z) (yRoot z) (d z) (A0 z (yRoot z))
    (eta z (yRoot z)) (legA z*(lam1 z (yRoot z)+lam2 z (yRoot z))+nu z (yRoot z))
    ha (legB_pos hz.1).ne' hA he ht
  rw [prefix_columns hz, small_columns_1792 hz _ (by simp [small]) (by simp [small])]
  simpa [small] using hh

theorem small_norm_1536_le {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hu : z < 3/4)
    (hc : lam2 z (yRoot z) ≤ 0)
    (hw : 0 ≤ 2 * (legB z * yRoot z / A0 z (yRoot z)) + lam2 z (yRoot z)) :
    ‖aePrefixForce z 0 1 (small z 0) 1536‖ ≤ 1 := by
  have hn := small_norm_1792 hz hu
  have hr := small_real_1792 hz
  rw [small_prefix_1536 hz]
  have hsq : ‖aePrefixForce z 0 1 (small z 0) 1792 - (lam2 z (yRoot z) : ℂ)‖^2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply] at hn ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at *
    rw [hr] at hn ⊢
    nlinarith only [hn, mul_nonneg (neg_nonneg.mpr hc) hw]
  nlinarith only [hsq, norm_nonneg (aePrefixForce z 0 1 (small z 0) 1792 - (lam2 z (yRoot z) : ℂ))]

theorem small_255_scalar (a b y d k A B e v t : ℝ)
    (hab : a^2+b^2=1) (hb : b ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (he : e=(a*d-b^2*y)/(b*A))
    (ht : t=b*(a*y+d)/A+a*e)
    (hv : v=((k-a*y)/B-d/A)/b)
    (hF : 2*b^2*y/A+(y-a*k)/B=0)
    (hBB : B^2=(y-a*k)^2+b^2*k^2) :
    (a*(t-v)-2*e)^2+(b*(t+v))^2=1 := by
  have ht' : t=d/(b*A) := by
    rw [ht, he]
    field_simp [hb,hA]
    linear_combination d * b * A^2 * hab
  have hi : b*(t+v)=(k-a*y)/B := by
    rw [ht',hv]
    field_simp [hb,hA,hB]
    ring
  have hr := small_re_scalar a b y d A e t hab hb hA he ht
  have hr' : a*(t-v)-2*e= -(b*y/B) := by
    have f : b*y/A = (a*k-y)/(2*b*B) := by
      field_simp [hb,hA,hB] at hF ⊢
      linear_combination hF
    -- t-v = 2*t-(t+v)
    have hi' : t+v=(k-a*y)/(b*B) := by
      apply (eq_div_iff (mul_ne_zero hb hB)).mpr
      calc
        (t+v)*(b*B) = (b*(t+v))*B := by ring
        _ = k-a*y := by rw [hi]; field_simp
    calc
      a*(t-v)-2*e = -2*(e-a*t)-a*(t+v) := by ring
      _ = -(b*y/B) := by
        rw [hr, hi']
        have f : 2*b*y/A = (a*k-y)/(b*B) := by
          field_simp [hb,hA,hB] at hF ⊢
          linear_combination hF
        rw [show -2 * (-(b*y/A)) = 2*b*y/A by ring, f]
        field_simp [hb,hB]
        linear_combination y * B * hab
  have hu : (b*y)^2+(k-a*y)^2=B^2 := by
    linear_combination (y^2-k^2) * hab - hBB
  rw [hr', hi, neg_sq, div_pow, div_pow, ← add_div, hu]
  exact div_self (pow_ne_zero _ hB)

theorem small_norm_255 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hu : z < 3/4) :
    ‖aePrefixForce z 0 1 (small z 0) 255‖ ^ 2 = 1 := by
  let y := yRoot z
  let a := legA z
  let b := legB z
  let v := nu z y
  let e := eta z y
  let t := a*(lam1 z y+lam2 z y)+v
  have hab : a^2+b^2=1 := legs_sq hz.1.le hz.2.le
  have hb : b ≠ 0 := (legB_pos hz.1).ne'
  have hA := (A0_pos hz.1 hz.2.le y).ne'
  have hB := (B0_pos hz.1 hu y).ne'
  have he : e = (a*d z-b^2*y)/(b*A0 z y) := by
    dsimp [e,a,b]
    rw [legB_sq hz.1.le]
    rfl
  have ht : t = b*(a*y+d z)/A0 z y+a*e := small_t hz y
  have hv : v = ((k z-a*y)/B0 z y-d z/A0 z y)/b := rfl
  have hf : 2*b^2*y/A0 z y+(y-a*k z)/B0 z y=0 := by
    dsimp [a,b,y]
    rw [legB_sq hz.1.le]
    exact (yRoot_spec hz.1 hu).2
  have hbb : (B0 z y)^2=(y-a*k z)^2+b^2*(k z)^2 := by
    dsimp [a,b]
    rw [legB_sq hz.1.le, B0_sq hz.1.le]
  have hn := small_255_scalar a b y (d z) (k z) (A0 z y) (B0 z y)
    e v t hab hb hA hB he ht hv hf hbb
  have heq : aePrefixForce z 0 1 (small z 0) 255 =
      (⟨a*(t-v)-2*e, b*(t+v)⟩ : ℂ) := by
    rw [prefix_columns hz]
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, a,b,t,v,e,y] <;> nlinarith only [legs_sq hz.1.le hz.2.le, legB_sq hz.1.le, congrArg (fun x : ℝ => (lam1 z (yRoot z)+lam2 z (yRoot z))*x) (legs_sq hz.1.le hz.2.le), congrArg (fun x : ℝ => (lam1 z (yRoot z)+lam2 z (yRoot z))*x) (legB_sq hz.1.le)]
  rw [heq, Complex.sq_norm, Complex.normSq_apply]
  change (a*(t-v)-2*e)*(a*(t-v)-2*e) + (b*(t+v))*(b*(t+v)) = 1
  nlinarith only [hn]

end Bellman.RightPilot