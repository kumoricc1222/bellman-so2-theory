import Bellman.SO2.ExtremeChords
import Bellman.SO2.PathLength

/-! The circular order of three support directions controls the orientation
of their distinct contact vertices. -/

namespace Bellman.SO2

open Set
open scoped Convex

def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private theorem side_eq_cross (x y w : ℂ) : sideOfChord x y w = cross (y-x) (w-x) := by
  simp [sideOfChord, dot, cross, Complex.mul_re, Complex.mul_im]
  ring

private theorem cross_coordinates (u v a b : ℂ) :
    dot u a * dot v b - dot u b * dot v a = cross u v * cross a b := by
  unfold dot cross
  ring

/-- In coordinates dual to two sides of the triangle, at least two of the
three successive determinants of the outward normals are nonnegative. -/
private theorem two_nonneg {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (hx : u₀ ≤ 0) (hy : v₀ ≤ 0) (ha : 0 ≤ u₁) (hb : v₁ ≤ u₁)
    (hc : 0 ≤ v₂) (hd : u₂ ≤ v₂) :
    0 ≤ u₀*v₁-v₀*u₁ ∧ 0 ≤ u₁*v₂-v₁*u₂ ∨
    0 ≤ u₁*v₂-v₁*u₂ ∧ 0 ≤ u₂*v₀-v₂*u₀ ∨
    0 ≤ u₂*v₀-v₂*u₀ ∧ 0 ≤ u₀*v₁-v₀*u₁ := by
  have h₀ (hv : v₁ ≤ 0) : 0 ≤ u₀*v₁-v₀*u₁ :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hy ha).trans (mul_nonneg_of_nonpos_of_nonpos hx hv))
  have h₂ (hu : u₂ ≤ 0) : 0 ≤ u₂*v₀-v₂*u₀ :=
    sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hc hx).trans (mul_nonneg_of_nonpos_of_nonpos hu hy))
  have h₁ (h : v₁*u₂ ≤ 0) : 0 ≤ u₁*v₂-v₁*u₂ :=
    sub_nonneg.mpr (h.trans (mul_nonneg ha hc))
  rcases le_total v₁ 0 with hv | hv <;> rcases le_total u₂ 0 with hu | hu
  · exact Or.inr (Or.inr ⟨h₂ hu, h₀ hv⟩)
  · exact Or.inl ⟨h₀ hv, h₁ (mul_nonpos_of_nonpos_of_nonneg hv hu)⟩
  · exact Or.inr (Or.inl ⟨h₁ (mul_nonpos_of_nonneg_of_nonpos hv hu), h₂ hu⟩)
  · have hmid : 0 ≤ u₁*v₂-v₁*u₂ :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hd hv).trans (mul_le_mul_of_nonneg_right hb hc))
    rcases le_total v₀ u₀ with h | h
    · exact Or.inl ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h ha).trans
        (mul_le_mul_of_nonpos_left hb hx)), hmid⟩
    · exact Or.inr (Or.inl ⟨hmid, sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h hc).trans
        (mul_le_mul_of_nonpos_right hd hy))⟩)

/-- A cyclic triple of outward directions induces a nonnegative oriented area
for the selected contacts, including supporting-edge ties. -/
theorem support_triple_side_nonneg {x y w u v t : ℂ}
    (hxu : dot u y ≤ dot u x) (hxw : dot u w ≤ dot u x)
    (hyv : dot v x ≤ dot v y) (hyw : dot v w ≤ dot v y)
    (hwt : dot t x ≤ dot t w) (hwy : dot t y ≤ dot t w)
    (huvt : (0 < cross u v ∧ 0 < cross v t) ∨
      (0 < cross v t ∧ 0 < cross t u) ∨ (0 < cross t u ∧ 0 < cross u v)) :
    0 ≤ sideOfChord x y w := by
  have hd := two_nonneg
    (u₀ := dot u (y-x)) (v₀ := dot u (w-x))
    (u₁ := dot v (y-x)) (v₁ := dot v (w-x))
    (u₂ := dot t (y-x)) (v₂ := dot t (w-x))
    (by rw [dot_sub]; linarith only [hxu]) (by rw [dot_sub]; linarith only [hxw])
    (by rw [dot_sub]; linarith only [hyv]) (by simp only [dot_sub]; linarith only [hyw])
    (by rw [dot_sub]; linarith only [hwt]) (by simp only [dot_sub]; linarith only [hwy])
  simp only [cross_coordinates, ← side_eq_cross] at hd
  by_contra! h
  rcases huvt with ⟨h₀,h₁⟩ | ⟨h₁,h₂⟩ | ⟨h₂,h₀⟩ <;>
    rcases hd with ⟨g₀,g₁⟩ | ⟨g₁,g₂⟩ | ⟨g₂,g₀⟩ <;>
    exact (by first | exact (not_le_of_gt (mul_neg_of_pos_of_neg h₀ h)) g₀
                    | exact (not_le_of_gt (mul_neg_of_pos_of_neg h₁ h)) g₁
                    | exact (not_le_of_gt (mul_neg_of_pos_of_neg h₂ h)) g₂)

theorem cross_cis (α β : ℝ) : cross (cis α) (cis β) = Real.sin (β-α) := by
  simp only [cross, cis_re, cis_im, Real.sin_sub]
  ring

private theorem cross_cis_pos {α β : ℝ} (h₀ : α < β) (h₁ : β-α < Real.pi) :
    0 < cross (cis α) (cis β) :=
  by rw [cross_cis]; exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h₀) h₁

theorem cis_triple_signs {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hγα : γ < α+2*Real.pi) :
    (0 < cross (cis α) (cis β) ∧ 0 < cross (cis β) (cis γ)) ∨
    (0 < cross (cis β) (cis γ) ∧ 0 < cross (cis γ) (cis α)) ∨
    (0 < cross (cis γ) (cis α) ∧ 0 < cross (cis α) (cis β)) := by
  have hc (h : α+2*Real.pi-γ < Real.pi) : 0 < cross (cis γ) (cis α) := by
    rw [cross_cis, ← Real.sin_add_two_pi (α-γ)]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith only [hγα]
    · linarith only [h]
  by_cases h₀ : β-α < Real.pi
  · by_cases h₁ : γ-β < Real.pi
    · exact Or.inl ⟨cross_cis_pos hαβ h₀, cross_cis_pos hβγ h₁⟩
    · exact Or.inr (Or.inr ⟨hc (by linarith only [h₁,hαβ]), cross_cis_pos hαβ h₀⟩)
  · exact Or.inr (Or.inl ⟨cross_cis_pos hβγ (by linarith only [h₀,hγα]),
      hc (by linarith only [h₀,hβγ])⟩)

/-- Three distinct extreme vertices exposed in strict angular order are
counterclockwise in the boundary of the finite convex hull. -/
theorem support_extreme_triple_ccw {K : Set ℂ}
    {x y w : ℂ} (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ)
    (hw : w ∈ K.extremePoints ℝ) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hγα : γ < α+2*Real.pi)
    (hmaxx : ∀ v ∈ K, dot (cis α) v ≤ dot (cis α) x)
    (hmaxy : ∀ v ∈ K, dot (cis β) v ≤ dot (cis β) y)
    (hmaxw : ∀ v ∈ K, dot (cis γ) v ≤ dot (cis γ) w) :
    0 < sideOfChord x y w := by
  have h := support_triple_side_nonneg (hmaxx y hy.1) (hmaxx w hw.1)
    (hmaxy x hx.1) (hmaxy w hw.1) (hmaxw x hx.1) (hmaxw y hy.1)
    (cis_triple_signs hαβ hβγ hγα)
  exact lt_of_le_of_ne h (Ne.symm (third_extreme_off_chord hx hy hw hxy hxw.symm hyw.symm))

end Bellman.SO2
