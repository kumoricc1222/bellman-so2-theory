import Bellman.RightPilot.Arc25.ThreeRuns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Comparison

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

/-- Bound the small endpoint angle between its sine and tangent.
The weight terms still use its exact sine and cosine. -/
def estimate (lower : Bool) : Formula :=
  let z := Formula.coord 0
  let p := Formula.coord 1
  let q := Formula.coord 2
  let r := Formula.coord 3
  let one := Formula.lit 1
  let a := Formula.sqrt (one-z)
  let b := Formula.sqrt z
  let t := b * Formula.inv a
  let cr := Formula.cos r
  let sr := Formula.sin r
  let h := Formula.sqrt (one-z*(cr*cr))
  let ss := b*h-a*b*cr
  let cs := a*h+z*cr
  let s := if lower then ss * Formula.inv cs else ss
  let il := Formula.inv (Formula.sqrt (p*p+q*q))
  let ν := -(il*q) * Formula.inv b
  let κ := cs + t*(-sr - -ss)
  let η := -(il*p)
  a*b*((κ + η - a*ν) + ν + (one*Formula.inv a)*(r-s))

noncomputable def approx (z p q r s : ℝ) :=
  S28.radius z * (weight (legA z) (legB z) (legB z / legA z) (direction (pointP p q))
    (u r) (u (endAngle z r)) + nu (legB z) (direction (pointP p q)) + (1/legA z)*(r-s))

theorem estimate_eval (lower : Bool) {z p q r : ℝ}
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    (estimate lower).eval ![z,p,q,r] = approx z p q r
      (if lower then Real.tan (endAngle z r) else Real.sin (endAngle z r)) := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  have hn : ‖pointP p q‖ = Real.sqrt (p*p+q*q) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rfl
  have hx : (direction (pointP p q)).re = (Real.sqrt (p*p+q*q))⁻¹ * p := by
    rw [direction, hn]
    simp only [Complex.smul_re, smul_eq_mul, pointP]
  have hy : (direction (pointP p q)).im = (Real.sqrt (p*p+q*q))⁻¹ * q := by
    rw [direction, hn]
    simp only [Complex.smul_im, smul_eq_mul, pointP]
  cases lower <;>
    simp [estimate,Formula.eval,approx,weight,eta,nu,kappa,hx,hy,
      u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,Real.tan_eq_sin_div_cos,
      hc,hs,S28.radius,cosEnd,sinEnd,height,legA,legB,div_eq_mul_inv,pow_two]

theorem sandwich {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    (estimate true).eval ![z,p,q,r] ≤ total z p q r ∧
      total z p q r ≤ (estimate false).eval ![z,p,q,r] := by
  rw [estimate_eval true hz hr,estimate_eval false hz hr]
  have he := (endAngle_spec hz hr).2.2
  have ht := Real.le_tan he.1
    (by linarith only [he.2,hr.2,Real.pi_gt_three] : endAngle z r < Real.pi/2)
  have hs := Real.sin_le he.1
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  have anti : Antitone (approx z p q r) := by
    intro x y h
    apply mul_le_mul_of_nonneg_left _ (radius_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left h _) (one_div_nonneg.mpr ha.le))
  exact ⟨anti ht,anti hs⟩

def enclose (lower : Bool) (B : Fin 4 → GridInterval) : Option GridInterval := do
  let t ← (estimate lower).run (fun i => SlopeBox.const (ι := Fin 1) (B i))
  return t.val

theorem enclose_sound {lower : Bool} {B : Fin 4 → GridInterval}
    {x : Fin 4 → ℝ} (h : ∀ i, (B i).Contains (x i)) {J : GridInterval}
    (hc : enclose lower B = some J) : J.Contains ((estimate lower).eval x) := by
  simp only [enclose,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  have v : ∀ i, (SlopeBox.const (ι := Fin 1) (B i)).Encloses
      0 0 (x i) (x i) := fun i => SlopeBox.const_sound _ (h i)
  exact (Formula.sound v ht).1

end Bellman.RightPilot.Arc25.Comparison
