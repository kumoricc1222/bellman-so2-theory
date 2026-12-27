import Bellman.RightPilot.Arc25.Harmonic
import Bellman.RightPilot.Arc25.Expr

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Score
open Arc25
noncomputable section

private def quarter (t : ℚ) : Formula × Formula :=
  (Formula.cos (.lit (|t|/4)),
    if t < 0 then .neg (.sin (.lit (|t|/4))) else .sin (.lit (|t|/4)))

private def doubleAngle (p : Formula × Formula) : Formula × Formula :=
  (.sub (.mul p.1 p.1) (.mul p.2 p.2), .add (.mul p.2 p.1) (.mul p.1 p.2))

private def angle (t : ℚ) : Formula × Formula := doubleAngle (doubleAngle (quarter t))

private theorem quarter_eval (t : ℚ) (v : Fin 4 → ℝ) :
    (quarter t).1.eval v = Real.cos ((t:ℝ)/4) ∧
    (quarter t).2.eval v = Real.sin ((t:ℝ)/4) := by
  by_cases h : t < 0
  · have h' : (t:ℝ) < 0 := by exact_mod_cast h
    simp [quarter, h, abs_of_neg h, Formula.eval, neg_div, Real.cos_neg, Real.sin_neg]
  · have h' : 0 ≤ (t:ℝ) := by exact_mod_cast (le_of_not_gt h)
    simp [quarter, h, abs_of_nonneg (le_of_not_gt h), Formula.eval]

private theorem double_eval {p : Formula × Formula} {v : Fin 4 → ℝ} {x : ℝ}
    (hc : p.1.eval v = Real.cos x) (hs : p.2.eval v = Real.sin x) :
    (doubleAngle p).1.eval v = Real.cos (2*x) ∧
      (doubleAngle p).2.eval v = Real.sin (2*x) := by
  simp only [doubleAngle, Formula.eval, hc, hs]
  rw [show 2*x = x+x by ring, Real.cos_add, Real.sin_add]
  exact ⟨rfl, rfl⟩

private theorem angle_eval (t : ℚ) (v : Fin 4 → ℝ) :
    (angle t).1.eval v = Real.cos (t:ℝ) ∧ (angle t).2.eval v = Real.sin (t:ℝ) := by
  obtain ⟨hc,hs⟩ := quarter_eval t v
  obtain ⟨hc',hs'⟩ := double_eval hc hs
  obtain ⟨hc'',hs''⟩ := double_eval hc' hs'
  have he : 2*(2*((t:ℝ)/4)) = (t:ℝ) := by ring
  exact ⟨by simpa only [angle, he] using hc'', by simpa only [angle, he] using hs''⟩

/-- Formula for the support score. Each pair contains the real and imaginary
coordinates of one witness. -/
def term (t : ℚ) (X Y H : Formula × Formula) : Formula :=
  let a := Formula.sqrt (.sub (.lit 1) (.coord 0))
  let b := Formula.sqrt (.coord 0)
  let i := Formula.sub (.mul b (.sub X.1 H.1)) (.mul a (.sub Y.2 H.2))
  let j := Formula.sub (.neg (.mul b (.sub X.2 H.2))) (.mul a (.sub Y.1 H.1))
  .add (.mul i (angle t).1) (.mul j (angle t).2)

theorem term_eval (t : ℚ) (z χ r : ℝ) (X Y H : Formula × Formula)
    (x y h : ℂ)
    (hx₁ : X.1.eval ![z,χ,r,0] = x.re) (hx₂ : X.2.eval ![z,χ,r,0] = x.im)
    (hy₁ : Y.1.eval ![z,χ,r,0] = y.re) (hy₂ : Y.2.eval ![z,χ,r,0] = y.im)
    (hh₁ : H.1.eval ![z,χ,r,0] = h.re) (hh₂ : H.2.eval ![z,χ,r,0] = h.im) :
    (term t X Y H).eval ![z,χ,r,0] = score z (t:ℝ) x y h := by
  rw [score_harmonic]
  obtain ⟨hc,hs⟩ := angle_eval t ![z,χ,r,0]
  simp only [term, Formula.eval, Matrix.cons_val_zero, hx₁,hx₂,hy₁,hy₂,hh₁,hh₂,
    hc,hs, legA,legB,Complex.sub_re,Complex.sub_im]
  norm_num

end
end Bellman.RightPilot.Arc24.Score
