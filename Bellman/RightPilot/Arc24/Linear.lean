import Bellman.SO2.Model

open Bellman.SO2
namespace Bellman.RightPilot.Arc24.Linear

/-- Oriented area in the real plane. -/
def det2 (u w : ℂ) : ℝ := u.re*w.im - u.im*w.re

def denom (u w Z₁ u₂ C₁ n : ℂ) : ℝ :=
  det2 u w * dot (Z₁+u₂) n - det2 Z₁ w * dot C₁ n

def numer (u Z₀ Z₁ u₂ C₀ C₁ n : ℂ) (ρ : ℝ) : ℝ :=
  det2 u Z₀ * dot u₂ n + det2 u Z₁ * (ρ + dot C₀ n) +
    det2 Z₀ Z₁ * dot (C₁-u) n

def Solves (u w Z₀ Z₁ u₂ C₀ C₁ n : ℂ) (ρ v h ℓ : ℝ) : Prop :=
  v • u + h • w = Z₀ + ℓ • Z₁ ∧
    dot (Z₀ + ℓ • (Z₁+u₂) - C₀ - v • C₁) n = ρ

private theorem first_eq {u w Z₀ Z₁ : ℂ} {v h ℓ : ℝ}
    (he : v • u + h • w = Z₀ + ℓ • Z₁) : Z₀ = v • u + h • w - ℓ • Z₁ := by
  rw [he]
  abel

/-- Elimination gives the inserted length equation even if `det2 u w = 0`. -/
theorem length_equation {u w Z₀ Z₁ u₂ C₀ C₁ n : ℂ} {ρ v h ℓ : ℝ}
    (hs : Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ v h ℓ) :
    h * denom u w Z₁ u₂ C₁ n = numer u Z₀ Z₁ u₂ C₀ C₁ n ρ := by
  obtain ⟨he,hd⟩ := hs
  have hz := first_eq he
  subst Z₀
  unfold denom numer det2 dot at *
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at *
  linear_combination (u.re * Z₁.im - u.im * Z₁.re) * hd

def ellNumer (u w Z₀ C₀ C₁ n : ℂ) (ρ : ℝ) : ℝ :=
  det2 Z₀ w * dot C₁ n + det2 u w * (ρ + dot C₀ n - dot Z₀ n)

def vNumer (w Z₀ Z₁ u₂ C₀ n : ℂ) (ρ : ℝ) : ℝ :=
  det2 Z₁ w * (ρ + dot C₀ n - dot Z₀ n) + det2 Z₀ w * dot (Z₁+u₂) n

/-- A nonzero denominator suffices for the full three-variable linear system. -/
theorem existsUnique_solves {u w Z₀ Z₁ u₂ C₀ C₁ n : ℂ} {ρ : ℝ}
    (hd : denom u w Z₁ u₂ C₁ n ≠ 0) :
    ∃! x : ℝ × ℝ × ℝ, Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ x.1 x.2.1 x.2.2 := by
  let D := denom u w Z₁ u₂ C₁ n
  let V := vNumer w Z₀ Z₁ u₂ C₀ n ρ
  let H := numer u Z₀ Z₁ u₂ C₀ C₁ n ρ
  let E := ellNumer u w Z₀ C₀ C₁ n ρ
  have hD : D ≠ 0 := hd
  have hs : Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ (V/D) (H/D) (E/D) := by
    unfold Solves
    constructor
    · apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] <;>
        field_simp [hD] <;>
        simp only [D,V,H,E,denom,numer,ellNumer,vNumer,det2,dot,
          Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring
    · simp only [dot, Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul]
      field_simp [hD]
      simp only [D,V,H,E,denom,numer,ellNumer,vNumer,det2,dot,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring
  refine ⟨(V/D,H/D,E/D), hs, ?_⟩
  rintro ⟨v,h,ℓ⟩ hx
  have hh := length_equation hx
  have hh' : h = H / D := (eq_div_iff hD).2 hh
  have he : ℓ = E / D := by
    apply (eq_div_iff hD).2
    obtain ⟨h₁,h₂⟩ := hx
    have hre := congrArg Complex.re h₁
    have him := congrArg Complex.im h₁
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hre him
    simp only [dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] at h₂
    simp only [D,E,denom,ellNumer,det2,dot,Complex.add_re,Complex.add_im]
    linear_combination
      ((C₁.re*n.re+C₁.im*n.im)*w.im) * hre -
      ((C₁.re*n.re+C₁.im*n.im)*w.re) * him +
      (u.re*w.im-u.im*w.re) * h₂
  have hv : v = V / D := by
    apply (eq_div_iff hD).2
    obtain ⟨h₁,h₂⟩ := hx
    have hre := congrArg Complex.re h₁
    have him := congrArg Complex.im h₁
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hre him
    simp only [dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] at h₂
    simp only [D,V,denom,vNumer,det2,dot,Complex.add_re,Complex.add_im]
    linear_combination
      (((Z₁.re+u₂.re)*n.re+(Z₁.im+u₂.im)*n.im)*w.im) * hre -
      (((Z₁.re+u₂.re)*n.re+(Z₁.im+u₂.im)*n.im)*w.re) * him +
      (Z₁.re*w.im-Z₁.im*w.re) * h₂
  simp only [Prod.mk.injEq]
  exact ⟨hv,hh',he⟩

end Bellman.RightPilot.Arc24.Linear
