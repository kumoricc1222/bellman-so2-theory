import Bellman.SO2.S27.FiniteCalibration
import Bellman.SO2.S28.Support

namespace Bellman.SO2.S27
open Set

noncomputable def labelAngle (θ p q : ℝ) (i : Fin 25) : ℝ :=
  (![0,p+θ,q+θ,θ,Real.pi/2-θ,Real.pi/2,p+θ+Real.pi/2,q+θ+Real.pi/2,θ+Real.pi/2,
     Real.pi-θ,Real.pi+p,Real.pi+q,Real.pi,p+θ+Real.pi,q+θ+Real.pi,θ+Real.pi,
     3*Real.pi/2-θ,3*Real.pi/2,p+θ+3*Real.pi/2,q+θ+3*Real.pi/2,θ+3*Real.pi/2,
     2*Real.pi-θ,2*Real.pi+p,2*Real.pi+q,2*Real.pi] : Fin 25 → ℝ) i

private noncomputable def slotOffset (θ : ℝ) (i : Fin 3) : ℝ :=
  (![0,θ+Real.pi/2,θ+Real.pi] : Fin 3 → ℝ) i

theorem label_angles_sorted {θ p q : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < Real.pi/4)
    (hp : -θ < p) (hpq : p < q) (hq : q < 0) : StrictMono (labelAngle θ p q) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [labelAngle,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.addNat] <;>
    linarith only [hθ₁,hθ₂,hp,hpq,hq,Real.pi_pos]

theorem branch_label_angles_sorted (z : Icc (1/4 : ℝ) S28.e27)
    (h0 : (1/4:ℝ) < z) (h1 : (z:ℝ) < S28.e27) :
    StrictMono (labelAngle (S28.theta z) (entryAngle z (branchAngles z).1) (branchAngles z).2) := by
  have hz : (z:ℝ) ∈ Ioo 0 1 := ⟨by linarith only [h0],by linarith only [h1,S28.e27_mem_Ioo.2]⟩
  have hB : legB z < Real.sin (Real.pi/4) := by
    rw [Real.sin_pi_div_four]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hz.1.le,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h1,S28.e27_mem_Ioo.2]
  have ht : S28.theta z < Real.pi/4 :=
    (Real.arcsin_lt_iff_lt_sin' (show Real.pi/4 ∈ Ioc (-(Real.pi/2)) (Real.pi/2)
      from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)).mpr hB
  exact label_angles_sorted (S28.theta_mem hz).1 ht (strict_branch_entry z h1)
    (strict_branch_arc z h0) (arc_angle_order z).2

private theorem forestDirection_arg {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (α : ℝ)
    (n : ℂ) (i : Fin 3) :
    forestDirection z (cis α*n) i = cis (α+slotOffset (S28.theta z) i)*n := by
  have hX : firstNormal (legA z) (legB z) = cis (S28.theta z+Real.pi/2) := by
    apply Complex.ext <;> simp [firstNormal,Real.cos_add,Real.sin_add,S28.theta_sin hz,S28.theta_cos hz]
  have hE : secondNormal (legA z) (legB z) = cis (S28.theta z+Real.pi) := by
    apply Complex.ext <;> simp [secondNormal,Real.cos_add,Real.sin_add,S28.theta_sin hz,S28.theta_cos hz]
  fin_cases i
  · change cis α*n = cis (α+0)*n
    rw [add_zero]
  · change firstNormal (legA z) (legB z)*(cis α*n) = cis (α+(S28.theta z+Real.pi/2))*n
    rw [hX,←mul_assoc,mul_comm (cis (S28.theta z+Real.pi/2)) (cis α),←cis_add]
  · change secondNormal (legA z) (legB z)*(cis α*n) = cis (α+(S28.theta z+Real.pi))*n
    rw [hE,←mul_assoc,mul_comm (cis (S28.theta z+Real.pi)) (cis α),←cis_add]

private theorem cis_eq_offset {x y : ℝ} (h : x = y ∨ x = y+2*Real.pi ∨ x+2*Real.pi = y) :
    cis x = cis y := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact cis_periodic y
  · exact (cis_periodic x).symm

theorem direction_agrees_with_label {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (l q : ℝ) (n : ℂ) (f : Fin 10) (i : Fin 3) :
    forestDirection z (forestNormal z l q n f) i =
      cis (labelAngle (S28.theta z) (entryAngle z l) q (labelOf f i))*n := by
  rw [forestNormal,forestDirection_arg hz]
  congr 1
  fin_cases f <;> fin_cases i <;>
    simp [forestAngle,labelAngle,labelOf,slotOffset,S28.theta] <;>
    (try rw [←cis_zero]) <;> apply cis_eq_offset <;>
    first | (left; ring; done) | (right; left; ring; done) | (right; right; ring; done)

end Bellman.SO2.S27
