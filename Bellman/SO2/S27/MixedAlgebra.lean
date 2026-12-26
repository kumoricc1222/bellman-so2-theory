import Bellman.SO2.S27.MeshCalibration
import Bellman.SO2.S28.CleanMesh

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB selectMass)

theorem forestVector_eq {z : ℝ} (hz : z ∈ Icc 0 1) (v : ℂ) (j : Fin 3) :
    forestVector z v j = (![v,-atomB z*v,-atomA z*v] : Fin 3 → ℂ) j := by
  have hX : legB z • firstNormal (legA z) (legB z) = -atomB z := by
    apply Complex.ext
    · simp only [firstNormal,atomB,Complex.smul_re,Complex.neg_re,smul_eq_mul]
      rw [mul_neg,← pow_two,legB_sq hz.1]
    · simp [firstNormal,atomB,mul_comm]
  have hE : legA z • secondNormal (legA z) (legB z) = -atomA z := by
    apply Complex.ext
    · simp [secondNormal,atomA,← legA_sq hz.2,pow_two]
    · simp [secondNormal,atomA]
  fin_cases j
  · rfl
  · change legB z • (firstNormal (legA z) (legB z)*v) = -atomB z*v
    rw [← smul_mul_assoc,hX]
  · change legA z • (secondNormal (legA z) (legB z)*v) = -atomA z*v
    rw [← smul_mul_assoc,hE]

theorem corner_B {z : ℝ} (hz : z ∈ Ioo 0 1) :
    atomB z*cis (-S28.theta z) = ⟨0,-legB z⟩ := by
  have ha := legA_sq hz.2.le
  have hb := legB_sq hz.1.le
  apply Complex.ext <;>
    simp only [atomB,Complex.mul_re,Complex.mul_im,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
      S28.theta_cos hz,S28.theta_sin hz]
  · linear_combination -(legA z)*hb
  · linear_combination -(legB z)*ha

theorem mixedLoad_frame (z l p q : ℝ) (n : ℂ) (l1 l2 ν c : ℝ) (k : ℕ) (i : MeshSource k) :
    mixedLoad z l p q n l1 l2 ν c k i = mixedLoad z l p q 1 l1 l2 ν c k i*n := by
  cases i with
  | inl i =>
    cases i with
    | inl fi =>
      rcases fi with ⟨f,j⟩
      fin_cases j <;> simp [mixedLoad,sourceForce,forestVector,forestNormal,Complex.real_smul,mul_assoc]
    | inr j => fin_cases j <;> simp [mixedLoad,sourceForce,Complex.real_smul]
  | inr a =>
    rcases a with ⟨σ,i,j⟩
    fin_cases j <;> simp [mixedLoad,forestVector,meshNormal,Complex.real_smul,mul_assoc]

noncomputable def transferMass (z p q : ℝ) {k : ℕ} (f : ℕ) (arcVisit : ArcSource k → ℕ) : ℝ :=
  legA z * ∑ i : Fin (k+1), selectMass p q (fun i => decide (f < arcVisit (0,i,2))) i

def meshVisit {k : ℕ} (atomVisit : Fin 25 → ℕ) (arcVisit : ArcSource k → ℕ) : MeshSource k → ℕ
  | .inl a => atomVisit (sourceLabel a)
  | .inr a => arcVisit a

end Bellman.SO2.S27
