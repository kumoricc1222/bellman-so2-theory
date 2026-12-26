import Bellman.RightPilot.Arc25.SharedProfiles
import Bellman.SO2.PathLength

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

theorem u_chord_le (δ θ : ℝ) : ‖u δ - u θ‖ ≤ |δ-θ| := by
  have h := dist_arcAt_le 0 1 (-θ) (-δ)
  simp only [arcAt,zero_add,one_mul,norm_one,dist_eq_norm] at h
  rw [show -δ - -θ = -(δ-θ) by ring,abs_neg] at h
  exact h

theorem xProfile_chord {t r s δ : ℝ} (hs : 0 ≤ s) (hd : s ≤ δ)
    (hr : δ ≤ r) (hb : r ≤ 1/8) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖xProfile t r s δ - u s‖ ≤ 1/8 := by
  have h : ‖u δ - u r‖ ≤ 1/8 := (u_chord_le δ r).trans (by
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith)
  have he : xProfile t r s δ - u s = (t:ℂ)*Complex.I*(u δ-u r) := by
    unfold xProfile
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_I,mul_one]
  exact (mul_le_mul_of_nonneg_left h ht).trans (by linarith)

theorem u_short_chord {r s δ : ℝ} (hs : 0 ≤ s) (hd : s ≤ δ)
    (hr : δ ≤ r) (hb : r ≤ 1/8) : ‖u δ - u s‖ ≤ 1/8 :=
  (u_chord_le δ s).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hd)]; linarith)

theorem qProfile_chord {P : ℂ} {t r s δ : ℝ} (hs : 0 ≤ s) (hd : s ≤ δ)
    (hr : δ ≤ r) (hb : r ≤ 1/8) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖qProfile P t r δ - direction P‖ ≤ 1/4 := by
  have h : ‖u r - u δ‖ ≤ 1/8 := (u_chord_le r δ).trans (by
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith)
  have he : qProfile P t r δ - direction P = (1+(t:ℂ)*Complex.I)*(u r-u δ) := by
    unfold qProfile turn
    ring
  have hc : ‖(1+(t:ℂ)*Complex.I : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
                        abs_of_nonneg ht,Complex.norm_I]; linarith
  rw [he,norm_mul]
  exact (mul_le_mul hc h (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem direction_real_chord {p q : ℝ} (hp : 7/10 ≤ |p|) (hq : |q| ≤ 23/100) :
    ‖(⟨-eta (direction (pointP p q)),0⟩ : ℂ) - direction (pointP p q)‖ ≤ 1/2 := by
  have hn : 7/10 ≤ ‖pointP p q‖ := hp.trans (Complex.abs_re_le_norm (pointP p q))
  have hn0 : 0 < ‖pointP p q‖ := by linarith
  have hi : |(direction (pointP p q)).im| ≤ 1/2 := by
    simp only [direction,Complex.smul_im,smul_eq_mul,abs_mul,abs_inv,
      abs_of_nonneg (norm_nonneg _)]
    change ‖pointP p q‖⁻¹ * |q| ≤ 1/2
    apply (inv_mul_le_iff₀ hn0).2
    linarith
  have he : (⟨-eta (direction (pointP p q)),0⟩ : ℂ) - direction (pointP p q) =
      (-(direction (pointP p q)).im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [eta,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,Complex.norm_I,mul_one]
  exact hi

theorem shared_angle_bounds {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    Atlas.selected z 2 ≤ 1/8 ∧ 0 ≤ legB z / legA z ∧ legB z / legA z ≤ 1 := by
  obtain ⟨c,hc,hz⟩ := shared_profile_cover lo hi
  have hm : c ∈ Atlas.cells := by
    rcases hc with h|h|h <;> subst c <;> simp [Atlas.cells]
  have hx := (Atlas.selected_mem hm hz).1
  have hr : c.R.rational.hi ≤ 1/8 := by
    rcases hc with h|h|h <;> subst c <;> decide +kernel
  have hr' : (c.R.rational.hi:ℝ) ≤ 1/8 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hr
  have ht : 0 < legA z := legA_pos (by linarith)
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  refine ⟨hx.2.2.2.2.trans hr', div_nonneg hb ht.le, (div_le_one ht).2 ?_⟩
  have ha2 := legA_sq (by linarith only [hi] : z ≤ 1)
  have hb2 := legB_sq (by linarith only [lo] : 0 ≤ z)
  nlinarith

theorem shared_direction_chord {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    let P := pointP (Atlas.selected z 0) (Atlas.selected z 1)
    ‖(⟨-eta (direction P),0⟩ : ℂ) - direction P‖ ≤ 1/2 := by
  obtain ⟨c,hc,hz⟩ := shared_profile_cover lo hi
  have hm : c ∈ Atlas.cells := by
    rcases hc with h|h|h <;> subst c <;> simp [Atlas.cells]
  have hx := (Atlas.selected_mem hm hz).1
  have hp : c.P.rational.hi ≤ -7/10 := by
    rcases hc with h|h|h <;> subst c <;> decide +kernel
  have hq : -(23/100:ℚ) ≤ c.Q.rational.lo ∧ c.Q.rational.hi ≤ 23/100 := by
    rcases hc with h|h|h <;> subst c <;> decide +kernel
  have hp' : (c.P.rational.hi:ℝ) ≤ -7/10 := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp
  have hq' : -(23/100:ℝ) ≤ c.Q.rational.lo ∧ (c.Q.rational.hi:ℝ) ≤ 23/100 := by
    constructor
    · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq.1
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq.2
  apply direction_real_chord
  · rw [abs_of_nonpos (by linarith only [hx.2.1.2,hp'])]
    linarith only [hx.2.1.2,hp']
  · exact abs_le.mpr ⟨hq'.1.trans hx.2.2.1.1,hx.2.2.1.2.trans hq'.2⟩

end
end Bellman.RightPilot.Arc25
