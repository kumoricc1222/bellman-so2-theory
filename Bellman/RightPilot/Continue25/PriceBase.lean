import Bellman.RightPilot.Arc25.MassPoints

open Set Bellman.SO2 Bellman.RightPilot.Arc25
open Bellman.RightPilot.Arc25.Atlas Bellman.RightPilot.Arc25.Comparison
namespace Bellman.RightPilot.Continue25.Price
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

/-- The cubic correction gives a sharper lower bound for the endpoint angle. -/
def estimatePrice : Formula :=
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
  let s := ss + ss*ss*ss * Formula.lit (1/6)
  let il := Formula.inv (Formula.sqrt (p*p+q*q))
  let ν := -(il*q) * Formula.inv b
  let κ := cs + t*(-sr - -ss)
  let η := -(il*p)
  a*b*((κ + η) + (one-a)*ν + (one*Formula.inv a)*(r-s))

theorem estimatePrice_eval {z p q r : ℝ}
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    estimatePrice.eval ![z,p,q,r] = approx z p q r
      (Real.sin (endAngle z r) + (Real.sin (endAngle z r))^3/6) := by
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
  have ha : Real.sqrt (1-z) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hz.2])).ne'
  have hb : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz.1).ne'
  simp [estimatePrice,Formula.eval,approx,weight,eta,nu,kappa,hx,hy,
    u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,S28.radius,cosEnd,
    sinEnd,height,legA,legB,div_eq_mul_inv,pow_two,ha,hb] <;> ring

theorem sin_cubic_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x + (Real.sin x)^3/6 ≤ x := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => y - Real.sin y - (Real.sin y)^3/6)
      (1 - Real.cos y - (3 * (Real.sin y)^2 * Real.cos y)/6) y := by
    convert ((hasDerivAt_id y).sub (Real.hasDerivAt_sin y)).sub
      (((Real.hasDerivAt_sin y).pow 3).div_const 6) using 1 <;> ring
  have hn (y : ℝ) : 0 ≤ 1 - Real.cos y - (3 * (Real.sin y)^2 * Real.cos y)/6 := by
    have h := Real.sin_sq_add_cos_sq y
    have h1 : Real.cos y ≤ 1 - (Real.sin y)^2/2 := by
      nlinarith [sq_nonneg (Real.cos y - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 1 + (Real.sin y)^2/2 by positivity)
    nlinarith [sq_nonneg ((Real.sin y)^2)]
  have hm : Monotone (fun y : ℝ => y - Real.sin y - (Real.sin y)^3/6) :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
      (fun y => by rw [(hd y).deriv]; exact hn y)
  have h := hm hx
  simp at h
  linarith

theorem price_upper {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) : total z p q r ≤ estimatePrice.eval ![z,p,q,r] := by
  rw [estimatePrice_eval hz hr]
  have he := (endAngle_spec hz hr).2.2
  have hs := sin_cubic_le (endAngle z r) he.1
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  unfold total mass approx
  apply mul_le_mul_of_nonneg_left _ (radius_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hs _) (one_div_nonneg.mpr ha.le))

def priceEnclose (B : Fin 4 → GridInterval) : Option GridInterval := do
  let t ← estimatePrice.run (fun i => SlopeBox.const (ι := Fin 1) (B i))
  return t.val

theorem priceEnclose_sound {B : Fin 4 → GridInterval}
    {x : Fin 4 → ℝ} (h : ∀ i, (B i).Contains (x i)) {J : GridInterval}
    (hc : priceEnclose B = some J) : J.Contains (estimatePrice.eval x) := by
  simp only [priceEnclose,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  have v : ∀ i, (SlopeBox.const (ι := Fin 1) (B i)).Encloses
      0 0 (x i) (x i) := fun i => SlopeBox.const_sound _ (h i)
  exact (Formula.sound v ht).1

/-- Identify a narrow root in a parent fibre and bound its normalized mass. -/
theorem point_bound {z : ℝ} {c parent : Cell} (hp : parent ∈ cells)
    (hh : nested c.Z parent.Z ∧ nested c.P parent.P ∧
      nested c.Q parent.Q ∧ nested c.R parent.R)
    (hu : c.UniqueRoot) (ha : c.admissible) (hz : c.Z.Contains z)
    (ht : z ∈ Ioo (0:ℝ) (1/2)) (q L : ℚ) (hq : 0 ≤ (q:ℝ)) (hL : 0 ≤ (L:ℝ))
    (hr : (q:ℝ)^2 ≤ (1-z)*z)
    (hj : (priceEnclose ![c.Z,c.P,c.Q,c.R]).any
      (fun j => decide (j.rational.hi < q*L)) = true) :
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < (L:ℝ) := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := hu z hz
  have hb : parent.Contains z (x 0) (x 1) (x 2) :=
    ⟨nested_mem hh.1 hx.1,nested_mem hh.2.1 hx.2.1,
      nested_mem hh.2.2.1 hx.2.2.1,nested_mem hh.2.2.2 hx.2.2.2⟩
  have e : selected z = x := selected_eq ⟨⟨parent,hp,hb⟩,he⟩
  have hz1 : z < 1 := by linarith only [ht.2]
  have hrad : 0 < S28.radius z := mul_pos (legA_pos hz1) (legB_pos ht.1)
  have hl : (q:ℝ) ≤ S28.radius z := by
    apply (sq_le_sq₀ hq hrad.le).mp
    rw [S28.radius,mul_pow,legA_sq hz1.le,legB_sq ht.1.le]
    exact hr
  have hr' : x 2 ∈ Icc (0:ℝ) 1 :=
    (ha.range (x := x) hz ((Cell.domain_coords hz).mpr hx)).2
  have hv : ∀ i, (![c.Z,c.P,c.Q,c.R] i : GridInterval).Contains
      (![z,x 0,x 1,x 2] i) := by
    intro i
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
  have hh' := price_upper (p := x 0) (q := x 1) ht hr'
  apply lt_of_mul_lt_mul_left _ hrad.le
  change total z (selected z 0) (selected z 1) (selected z 2) < _
  rw [e]
  cases h : priceEnclose ![c.Z,c.P,c.Q,c.R] with
  | none => simp [h] at hj
  | some j =>
    simp only [h,Option.any_some,decide_eq_true_eq] at hj
    have hc := (Rat.cast_lt (K := ℝ)).mpr hj
    rw [Rat.cast_mul] at hc
    exact ((hh'.trans (priceEnclose_sound hv h).2).trans_lt hc).trans_le
      (mul_le_mul_of_nonneg_right hl hL)

end Bellman.RightPilot.Continue25.Price
