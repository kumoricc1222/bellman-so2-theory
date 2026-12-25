import Bellman.Triangle.Existence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Bellman.SO2 Bellman.Analysis
open scoped Real
noncomputable section
namespace Bellman.General

def unitCircumference : Curve :=
  (arcPath 0 ((1 / (2 * π) : ℝ) : ℂ) (-π) π).toContinuousMap

theorem unitCircumference_length : length unitCircumference = 1 := by
  unfold unitCircumference
  rw [length_arcPath _ _ (by linarith [Real.pi_pos]),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity),show 1 / (2*π) * (π - -π) = 1 by
      have h := Real.pi_pos; field_simp; ring, ENNReal.ofReal_one]

theorem unitCircumference_support (q : ℂ) :
    support (range unitCircumference) q = ‖q‖ / (2 * π) := by
  let r := 1 / (2 * π)
  have hr : 0 < r := by unfold r; positivity
  have bound (t : unitInterval) : ‖unitCircumference t‖ = r := by
    change ‖arcAt 0 (r : ℂ) (-π + (π - -π) * (t : ℝ))‖ = r
    rw [arcAt,zero_add,norm_mul,norm_cis,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
  apply le_antisymm
  · apply support_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    apply (dot_le q _).trans
    rw [bound]; unfold r; exact le_of_eq (by ring)
  · let t : unitInterval := ⟨(q.arg+π)/(2*π),div_nonneg
      (by linarith [Complex.neg_pi_lt_arg q]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi q])⟩
    have he : -π + (π - -π) * (t : ℝ) = q.arg := by
      dsimp [t]; have h := Real.pi_pos; field_simp; ring
    apply le_trans _ (dot_le_support (isCompact_range unitCircumference.continuous)
      (mem_range_self (f := unitCircumference) t) q)
    change _ ≤ dot q (arcAt 0 (r : ℂ) (-π + (π - -π) * (t : ℝ)))
    rw [he,arcAt,zero_add,← Complex.real_smul,dot_smul]
    have d : dot q (cis q.arg) = ‖q‖ := by
      have a : ‖q‖ • cis q.arg = q := by
        rw [Complex.real_smul]; exact Complex.norm_mul_exp_arg_mul_I q
      calc
        _ = dot (‖q‖ • cis q.arg) (cis q.arg) := congrArg (fun p => dot p (cis q.arg)) a.symm
        _ = _ := by rw [smul_dot,dot_self,norm_cis,one_pow,mul_one]
    rw [d]; unfold r; exact le_of_eq (by ring)

namespace Forest

theorem circle_score (T : Forest) :
    T.m (range unitCircumference) = T.perimeter / (2 * π) := by
  obtain ⟨q,hq,h,_⟩ := T.minimum (isCompact_range unitCircumference.continuous)
    (range_nonempty _)
  rw [← h, phi,perimeter]
  simp only [unitCircumference_support,norm_mul,hq,one_mul]
  ring

theorem circle_lower_bound (T : Forest) : T.perimeter / (2 * π) ≤ T.D :=
  T.circle_score ▸ T.unit_score unitCircumference unitCircumference_length.le

end Forest
end Bellman.General
