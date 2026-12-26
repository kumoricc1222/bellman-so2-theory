import Bellman.SO2.S27.TransferCheck

namespace Bellman.SO2.S27
open Set

def TransferBox.lengthCheck (r : TransferBox) : Bool :=
  match r.angles.massUpper r.Z r.U with
  | none => false
  | some upper =>
    decide (r.Z.hi ≤ 1/2 ∧ 0 ≤ upper ∧ r.Z.hi*(1-r.Z.hi)*upper^2 < 1)

theorem TransferBox.lengthCheck_sound (z : Icc (1/4 : ℝ) S28.e27) {r : TransferBox}
    (hz : r.Z.Contains (z:ℝ)) (hr : r.check = true) (h : r.lengthCheck = true) :
    legA z*legB z*candidateMass z < 1 := by
  simp only [TransferBox.check,Bool.and_eq_true_iff] at hr
  have hu : r.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp hr.1.1.1.1 with hb | hb
    · exact rootBoxCheck_sound z hz hb
    · exact sharpRootCheck_sound z hz hb
  unfold TransferBox.lengthCheck at h
  cases hmass : r.angles.massUpper r.Z r.U with
  | none => simp [hmass] at h
  | some upper =>
    rw [hmass] at h
    obtain ⟨hh,hu0,hU⟩ : r.Z.hi ≤ 1/2 ∧ 0 ≤ upper ∧ r.Z.hi*(1-r.Z.hi)*upper^2 < 1 :=
      of_decide_eq_true h
    have hM := r.angles.massUpper_sound z hz hu hr.1.1.1.2 hmass
    have hhi : (r.Z.hi:ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
    have uu : 0 ≤ (upper:ℝ) := by exact_mod_cast hu0
    have hcalc := Rat.cast_lt (K := ℝ).mpr hU
    push_cast at hcalc
    have hz0 : 0 ≤ (z:ℝ) := by linarith only [z.2.1]
    have hz1 : (z:ℝ) ≤ 1 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
    have hR : 0 ≤ legA z*legB z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrad : (legA z*legB z)^2 ≤ (r.Z.hi:ℝ)*(1-(r.Z.hi:ℝ)) := by
      rw [mul_pow,legA_sq hz1,legB_sq hz0]
      have hd := hz.2
      have hm := mul_nonneg (sub_nonneg.mpr hd)
        (show 0 ≤ 1-(z:ℝ)-(r.Z.hi:ℝ) by linarith only [hhi,hd])
      nlinarith only [hm]
    have hbound : (legA z*legB z*(upper:ℝ))^2 < 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hrad (sq_nonneg (upper:ℝ))).trans_lt hcalc
    exact (mul_le_mul_of_nonneg_left hM hR).trans_lt
      ((sq_lt_sq₀ (mul_nonneg hR uu) zero_le_one).mp (by simpa using hbound))

end Bellman.SO2.S27
