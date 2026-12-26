import Bellman.RightPilot.Arc25.Curve

open Set Bellman.SO2
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- Sum of the three support witnesses in the normalized manuscript coordinates. -/
def score (z δ : ℝ) (X Y H : ℂ) : ℝ :=
  legB z * dot (u δ) (X-H) + legA z * dot (n δ) (Y-H)

def Covers (z : ℝ) (W : Set ℂ) (δ : ℝ) : Prop :=
  ∃ X ∈ W, ∃ Y ∈ W, ∃ H ∈ W, 1 ≤ score z δ X Y H

theorem physical_dot (z : ℝ) (m X : ℂ) :
    dot m (physical z X) = S28.radius z * dot (frame z m) X := by
  rw [physical,dot_smul]
  simp only [dot,frame,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem angles {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {m : ℂ} (hm : ‖m‖ = 1) :
    ∃ δ : ℝ, frame z (firstNormal (legA z) (legB z) * m) = u δ ∧
      frame z (secondNormal (legA z) (legB z) * m) = n δ := by
  have hf : ‖firstNormal (legA z) (legB z)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [firstNormal]
    nlinarith only [legs_sq hz.1.le hz.2.le]
  have hn : ‖frame z (firstNormal (legA z) (legB z) * m)‖ = 1 := by
    rw [norm_frame (Ioo_subset_Icc_self hz),norm_mul,hf,hm,one_mul]
  obtain ⟨t,_,he⟩ := Complex.norm_eq_one_iff'.mp hn
  have h : frame z (firstNormal (legA z) (legB z) * m) = u (-t) := by
    rw [u,neg_neg]
    exact he.symm
  refine ⟨-t,h,?_⟩
  rw [n,← h]
  have ha : secondNormal (legA z) (legB z) = Complex.I * firstNormal (legA z) (legB z) := by
    apply Complex.ext <;> simp [secondNormal,firstNormal,Complex.mul_re,Complex.mul_im]
  rw [ha,mul_assoc]
  simp only [frame,map_mul,Complex.conj_I]
  ring

theorem escapes_of_cover {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {P B C D : ℂ} {ρ r s : ℝ}
    (h : ∀ δ, Covers z (witnesses P B C D ρ r s) δ) :
    EscapesAt z (path z P B C D ρ r s).toContinuousMap := by
  apply (escapesAt_iff_supportCost hz.1 hz.2 _).mpr
  intro m hm
  obtain ⟨δ,hx,hy⟩ := angles hz hm
  obtain ⟨X,hX,Y,hY,H,hH,hw⟩ := h δ
  let K := range (path z P B C D ρ r s)
  let f := firstNormal (legA z) (legB z) * m
  let g := secondNormal (legA z) (legB z) * m
  have hK : IsCompact K := isCompact_range (path z P B C D ρ r s).continuous
  have px := dot_le_support hK (visited hX) f
  have py := dot_le_support hK (visited hY) g
  have ph := dot_le_support hK (visited hH) m
  have hb : legB z • f + legA z • g + m = 0 := by
    unfold f g
    rw [normals_balance,legs_sq hz.1.le hz.2.le,sub_self,zero_smul]
  have eq : legB z * dot f (physical z H) + legA z * dot g (physical z H) +
      dot m (physical z H) = 0 := by
    rw [← smul_dot,← smul_dot,← add_dot,← add_dot,hb]
    simp [dot]
  have ev : S28.radius z * score z δ X Y H = legB z * dot f (physical z X) +
      legA z * dot g (physical z Y) + dot m (physical z H) := by
    rw [show dot m (physical z H) = -(legB z * dot f (physical z H) +
      legA z * dot g (physical z H)) by linarith only [eq]]
    simp only [f,g,physical_dot,hx,hy,score,dot_sub]
    ring
  change S28.radius z ≤ legB z * support K f + legA z * support K g + support K m
  calc
    _ ≤ S28.radius z * score z δ X Y H := le_mul_of_one_le_right (radius_nonneg _) hw
    _ ≤ _ := ev.trans_le (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left px (legB_pos hz.1).le)
      (mul_le_mul_of_nonneg_left py (legA_pos hz.2).le)) ph)

/-- The continuously moving middle contact exactly saturates the threshold. -/
theorem arc_score {z : ℝ} (hz : z < 1) (P D : ℂ) (δ : ℝ) :
    score z δ D
      (onArc (P + ((legB z / legA z : ℝ) : ℂ) * Complex.I * (D-P)) (1/legA z) δ) P = 1 := by
  have h := (legA_pos hz).ne'
  have hn : dot (n δ) (n δ) = 1 := by
    have hm : ‖n δ‖ = 1 := by simp [n,u,norm_mul]
    rw [dot_eq_re, mul_comm,unit_mul_conj hm,Complex.one_re]
  have hj : dot (n δ) (Complex.I * (D-P)) = -dot (u δ) (D-P) := by
    simp only [dot,n,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [score,onArc,mul_assoc _ Complex.I, ← Complex.real_smul]
  rw [show ∀ x y : ℂ, P+x+y-P = x+y by intros; abel]
  rw [dot_add,dot_smul,dot_smul,hn,hj]
  field_simp
  ring

end
end Bellman.RightPilot.Arc25
