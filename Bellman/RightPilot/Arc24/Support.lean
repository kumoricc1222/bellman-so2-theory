import Bellman.RightPilot.Arc24.Physical
import Bellman.RightPilot.Arc24.Path
import Bellman.RightPilot.Arc25.Witness

open Set Bellman.SO2
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc24
open Arc25 Frame
noncomputable section

/-- The two atoms use B and Q, while the center uses P. -/
structure Contacts24 (z : ℝ) (P Q B C D : ℂ) (ρ r s : ℝ) : Prop where
  vertical : D.re = 0
  first : -legA z * B.re - legB z * B.im = 1
  second : legB z * (-legB z * B.re - legA z * B.im) +
    legA z * (-legA z * Q.re + legB z * Q.im) = 1
  center : C = P + ((legB z / legA z : ℝ) : ℂ) * Complex.I * (D-P)
  radius : ρ = 1 / legA z
  touchB : dot (n r) (B-C) = ρ
  touchD : dot (n s) (D-C) = ρ

theorem contacts24_of_contacts {z χ r v h ℓ d : ℝ} (hc : contacts z χ r (v,h,ℓ) d) :
    let P := v • U χ
    let Q := P + h • W z χ r
    let B := Q + ℓ • V z χ r
    let D : ℂ := ⟨0,d⟩
    let C := P + ((legB z / legA z : ℝ) : ℂ) * Complex.I * (D-P)
    Contacts24 z P Q B C D (rad25 z) r (endAngle z r) := by
  exact ⟨rfl,hc.1.1,hc.1.2,rfl,rfl,hc.2.1,hc.2.2⟩

theorem Contacts24.touch {z ρ r s : ℝ} {P Q B C D : ℂ}
    (c : Contacts24 z P Q B C D ρ r s) (hz : z < 1)
    {δ : ℝ} {Y : ℂ} (hy : dot (n δ) (Y-C) = ρ) : score z δ D Y P = 1 := by
  have hn : dot (n δ) (n δ) = 1 := by
    have hm : ‖n δ‖ = 1 := by simp [n,u,norm_mul]
    rw [dot_eq_re,mul_comm,unit_mul_conj hm,Complex.one_re]
  have e : score z δ D (onArc C ρ δ) P = 1 := by
    rw [c.center,c.radius]
    exact arc_score hz P D δ
  rw [score,onArc,dot_sub,dot_sub,dot_add,dot_smul,hn] at e
  rw [score,dot_sub,dot_sub]
  rw [dot_sub] at hy
  rw [show dot (n δ) Y = dot (n δ) C + ρ by linarith only [hy]]
  simpa only [mul_one] using e

theorem Contacts24.closure {z ρ r s : ℝ} {P Q B C D : ℂ}
    (c : Contacts24 z P Q B C D ρ r s) :
    score z (-(Real.pi/2)) 0 D B = 1 ∧ score z (3*Real.pi/2) 0 0 B = 1 := by
  have eq : u (3*Real.pi/2) = u (-(Real.pi/2)) := by
    rw [u,u,neg_neg,show -(3*Real.pi/2) = Real.pi/2-2*Real.pi by ring,cis_periodic.sub_eq]
  simp only [score,n,eq]
  constructor <;> simp [u,dot,Complex.mul_re,Complex.mul_im,c.vertical] <;>
    linarith only [c.first]

theorem Contacts24.other {z ρ r s : ℝ} {P Q B C D : ℂ}
    (c : Contacts24 z P Q B C D ρ r s) (hz : z ∈ Ioo (0:ℝ) 1) :
    score z (seam z) B Q 0 = 1 ∧ score z (seam z) B Q D = 1 := by
  have ha : Real.cos (seam z) = -legB z := by
    simp [seam,Real.cos_add,S28.theta_sin hz]
  have hb : Real.sin (seam z) = legA z := by
    simp [seam,Real.sin_add,S28.theta_cos hz]
  constructor <;> rw [score_harmonic,ha,hb] <;>
    simp only [sub_zero,Complex.sub_re,Complex.sub_im,c.vertical] <;>
    linarith only [c.second]

/-- A full angular cover by the five-segment path's witnesses implies escape.
This theorem takes the cover as an input. -/
theorem escapes_of_cover {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {P Q B C D : ℂ} {ρ r s : ℝ}
    (h : ∀ δ, Covers z (witnesses P Q B C D ρ r s) δ) :
    EscapesAt z (path z P Q B C D ρ r s).toContinuousMap := by
  apply (escapesAt_iff_supportCost hz.1 hz.2 _).mpr
  intro m hm
  obtain ⟨δ,hx,hy⟩ := angles hz hm
  obtain ⟨X,hX,Y,hY,H,hH,hw⟩ := h δ
  let K := range (path z P Q B C D ρ r s)
  let f := firstNormal (legA z) (legB z) * m
  let g := secondNormal (legA z) (legB z) * m
  have hK : IsCompact K := isCompact_range (path z P Q B C D ρ r s).continuous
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

end
end Bellman.RightPilot.Arc24
