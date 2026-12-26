import Bellman.RightPilot.Arc24.Equations

open Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Length

noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

private def plus {α : Type*} [Add α] (x y : α × α) : α × α :=
  (x.1+y.1,x.2+y.2)
private def minus {α : Type*} [Sub α] (x y : α × α) : α × α :=
  (x.1-y.1,x.2-y.2)
private def smul {α : Type*} [Mul α] (a : α) (x : α × α) : α × α :=
  (a*x.1,a*x.2)
private def dot {α : Type*} [Add α] [Mul α] (x y : α × α) : α :=
  x.1*y.1+x.2*y.2
private def cross {α : Type*} [Sub α] [Mul α] (x y : α × α) : α :=
  x.1*y.2-x.2*y.1
private def rot {α : Type*} [Neg α] (x : α × α) : α × α := (-x.2,x.1)

/- The same straight-line expression is interpreted over reals and over Formula. -/
private def parts {α : Type*} [Add α] [Sub α] [Neg α] [Mul α] [Inv α]
    (one z χ r : α) (sqrt sin cos : α → α) : (α × α) × α :=
  let zero := z-z
  let a := sqrt (one-z)
  let b := sqrt z
  let t := b*a⁻¹
  let ρ := a⁻¹
  let cr := cos r
  let sr := sin r
  let H := sqrt (one-z*cr*cr)
  let S := b*H-a*b*cr
  let Cs := a*H+z*cr
  let u := (-cos χ,-sin χ)
  let ur := (cr,-sr)
  let us := (Cs,-S)
  let du := minus ur us
  let w := plus u (plus du (smul t (rot du)))
  let η := -u.1
  let ν := -u.2*b⁻¹
  let κ := Cs-t*(sr-S)
  let lam := κ+η-a*ν
  let u2 := minus (minus ur (smul lam (z,a*b))) (smul ν (a,b))
  let n := (-(sr),-cr)
  let Z0 := (-one,(a-one)*b⁻¹)
  let Z1 := (-z*u2.1-a*b*u2.2,-a*a*a*b⁻¹*u2.1-z*u2.2)
  let d0 := -ρ*(Cs+t*S)⁻¹
  let d1 := u.2+u.1*((S-t*Cs)*(Cs+t*S)⁻¹)
  let C0 := (-t*d0,zero)
  let C1 := plus u (smul t (rot (minus (zero,d1) u)))
  let Δ := cross u w
  let N := cross u Z0*dot u2 n + cross u Z1*(ρ+dot C0 n) +
    cross Z0 Z1*dot (minus C1 u) n
  let D := Δ*dot (plus Z1 u2) n-cross Z1 w*dot C1 n
  ((N,D),Δ)

/-- Real interpretation of the signed-length numerator. -/
def num (z χ r : ℝ) : ℝ := (parts 1 z χ r Real.sqrt Real.sin Real.cos).1.1
def den (z χ r : ℝ) : ℝ := (parts 1 z χ r Real.sqrt Real.sin Real.cos).1.2
def det (z χ r : ℝ) : ℝ := (parts 1 z χ r Real.sqrt Real.sin Real.cos).2
def value (z χ r : ℝ) : ℝ := num z χ r * (den z χ r)⁻¹

/-- Coordinates are z, χ, r, and the unused auxiliary coordinate. -/
def numerator : Formula :=
  (parts (.lit 1) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos).1.1
def denominator : Formula :=
  (parts (.lit 1) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos).1.2
def delta : Formula :=
  (parts (.lit 1) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos).2
def signed : Formula := numerator * denominator.inv

theorem numerator_eval (z χ r e : ℝ) :
    numerator.eval ![z,χ,r,e] = num z χ r := by
  simp [numerator, num, parts, plus, minus, smul, dot, cross, rot, Formula.eval]

theorem denominator_eval (z χ r e : ℝ) :
    denominator.eval ![z,χ,r,e] = den z χ r := by
  simp [denominator, den, parts, plus, minus, smul, dot, cross, rot, Formula.eval]

theorem delta_eval (z χ r e : ℝ) :
    delta.eval ![z,χ,r,e] = det z χ r := by
  simp [delta, det, parts, plus, minus, smul, dot, cross, rot, Formula.eval]

theorem signed_eval (z χ r e : ℝ) :
    signed.eval ![z,χ,r,e] = value z χ r := by
  simp only [signed, value, show (· * · : Formula → Formula → Formula) = Formula.mul from rfl,
    Formula.eval, numerator_eval, denominator_eval]

end
end Bellman.RightPilot.Arc24.Length
