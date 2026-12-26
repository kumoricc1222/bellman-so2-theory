import Bellman.RightPilot.Arc25.Upper

/-! Scalar residuals for the S25 contraction. Eliminate the terminal
arctangent and the ill-conditioned ratio in D before enclosing slopes. -/
open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

private theorem end_components {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) :
    legA z*cosEnd z r + legB z*sinEnd z r = height z r ∧
    legA z*sinEnd z r - legB z*cosEnd z r = -legB z*Real.cos r := by
  have ha := legA_sq (by linarith only [hz.2] : z ≤ 1)
  have hb := legB_sq hz.1.le
  unfold cosEnd sinEnd
  constructor
  · linear_combination height z r * ha + (height z r-legA z*Real.cos r) * hb
  · linear_combination -legB z*Real.cos r * ha

theorem terminal_y {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (p q r : ℝ) :
    (pointD z p q r).im = q - (1+p*legB z*Real.cos r)/height z r := by
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  obtain ⟨i,j⟩ := end_components hz r
  simp only [pointD,i,j,rad25,mul_one_div_cancel ha.ne']
  ring

theorem turning {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    turn (legB z/legA z) (u r-u (endAngle z r)) =
      ⟨Real.cos r + (legB z/legA z)*Real.sin r - height z r/legA z, -Real.sin r⟩ := by
  have ha := (legA_pos (by linarith only [hz.2] : z < 1)).ne'
  have e := endpoint_equation hz hr
  apply Complex.ext
  · obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
    simp only [turn,Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,u,cis_re,cis_im,
      Real.cos_neg,Real.sin_neg,hc,hs]
    field_simp
    linarith only [(end_components hz r).1]
  · simp only [turn,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,e]
    simp only [u,cis_im,Real.sin_neg]
    ring

def scalarF (z p q r : ℝ) : Fin 3 → ℝ :=
  let a := legA z
  let b := legB z
  let t := b/a
  let cr := Real.cos r
  let sr := Real.sin r
  let H := height z r
  let bx := (pointB z p q).re
  let by' := (pointB z p q).im
  let cx := p+t*((1+p*b*cr)/H)
  let cy := q-t*p
  let l := Real.sqrt (p*p+q*q)
  let m := Real.sqrt ((bx-p)*(bx-p)+(by'-q)*(by'-q))
  let vx := (bx-p)/m
  let vy := (by'-q)/m
  let i := vx-cr
  let j := vy+sr
  ![-sr*(bx-cx)-cr*(by'-cy)-1/a,
    p/l-vx+(a^2*i-a^3/b*j)/(a^2-b^2)+(cr+t*sr-H/a),
    q/l-vy+(-a*b*i+a^2*j)/(a^2-b^2)-sr]

def system (z : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ := scalarF z (w 0) (w 1) (w 2)

private theorem center_coords {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (p q r : ℝ) :
    (pointC z p q r).re = p+(legB z/legA z)*((1+p*legB z*Real.cos r)/height z r) ∧
    (pointC z p q r).im = q-(legB z/legA z)*p := by
  simp only [pointC,pointP,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,terminal_y hz]
  have h : (pointD z p q r).re = 0 := rfl
  rw [h]
  constructor <;> ring

private theorem dir_re (x : ℂ) : (direction x).re =
    x.re / Real.sqrt (x.re*x.re+x.im*x.im) := by
  rw [direction,Complex.smul_re,Complex.norm_def,Complex.normSq_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem dir_im (x : ℂ) : (direction x).im =
    x.im / Real.sqrt (x.re*x.re+x.im*x.im) := by
  rw [direction,Complex.smul_im,Complex.norm_def,Complex.normSq_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem scalar_iff {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    scalarF z p q r = 0 ↔ Root z p q r := by
  obtain ⟨i,j⟩ := center_coords hz p q r
  have c : scalarF z p q r 0 =
      dot (n r) (pointB z p q - pointC z p q r) - rad25 z := by
    simp only [scalarF, Matrix.cons_val_zero, dot,n,u,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,cis_re,cis_im,Real.sin_neg,
      Real.cos_neg,Complex.sub_re,Complex.sub_im,i,j,rad25]
    ring
  have g : stationary z (pointP p q) (pointB z p q) r (endAngle z r) ↔
      scalarF z p q r 1 = 0 ∧ scalarF z p q r 2 = 0 := by
    rw [stationary,turning hz hr,Complex.ext_iff]
    simp only [scalarF, Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,mt,dir_re,dir_im,pointP,u,cis_re,cis_im,Real.sin_neg,Real.cos_neg,
      sub_neg_eq_add]
    <;> simp only [sub_eq_add_neg,neg_mul]
    <;> rfl
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp ?_,g.mpr ?_⟩
    · rw [← c,h]; rfl
    · rw [h]; exact ⟨rfl,rfl⟩
  · intro h
    obtain ⟨l,k⟩ := g.mp h.gradient
    funext a
    fin_cases a
    · exact c.trans (sub_eq_zero.mpr h.contact)
    · exact l
    · exact k

end
end Bellman.RightPilot.Arc25
