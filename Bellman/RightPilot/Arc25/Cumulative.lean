import Bellman.RightPilot.Arc25.Gap
import Bellman.RightPilot.Arc25.GapGeometry

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- The initial atom is real, by the endpoint equation. -/
theorem xProfile_start {t r s : ℝ} (hd : (u s).im = t*((u r).re-(u s).re)) :
    xProfile t r s s = (kappa t (u r) (u s) : ℂ) := by
  apply Complex.ext
  · simp [xProfile,kappa,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
    ring
  · simp [xProfile,Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    linarith only [hd]

theorem xProfile_end (t r s : ℝ) : xProfile t r s r = u s := by
  simp [xProfile]

theorem qProfile_end (P : ℂ) (t r : ℝ) : qProfile P t r r = direction P := by
  simp [qProfile,turn]

/-- Adjacent atom and window identities in the S25 frame. The hypotheses
are the endpoint relation and stationarity in scalar balance coordinates. -/
theorem cumulative_balance {a b t : ℝ} (hb : b ≠ 0) (hab : a^2+b^2=1)
    (hg : 0 < a^2-b^2) (P u₂ ur us : ℂ)
    (hd : us.im = t*(ur.re-us.re))
    (hs : direction P-u₂ + mt a b (u₂-ur) + turn t (ur-us) = 0) :
    ur - (weight a b t (direction P) ur us : ℂ)*vq a b -
      (nu b (direction P) : ℂ)*j a b = u₂ ∧
    direction P + turn t (ur-us) = u₂ -
      (weight a b t (direction P) ur us : ℂ)*qa a b ∧
    (⟨-eta (direction P),0⟩ : ℂ) = ((direction P).re : ℂ) := by
  obtain ⟨hp,hq⟩ := balance hb hab hg (direction P) u₂ ur us hd hs
  constructor
  · unfold rb at hq
    linear_combination -hq
  constructor
  · unfold rp at hp
    linear_combination hp
  · apply Complex.ext <;> simp [eta]

theorem qProfile_start {P : ℂ} {t r s : ℝ} {u₂ : ℂ} {a b : ℝ}
    (h : direction P + turn t (u r-u s) = u₂ -
      (weight a b t (direction P) (u r) (u s) : ℂ)*qa a b) :
    qProfile P t r s = u₂ - (weight a b t (direction P) (u r) (u s) : ℂ)*qa a b := h

theorem beforeF_return (P : ℂ) :
    direction P - ((direction P).im : ℂ)*Complex.I = (⟨-eta (direction P),0⟩ : ℂ) := by
  apply Complex.ext <;> simp [eta,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]

theorem selected_cumulative {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    let a := legA z
    let b := legB z
    let P := Gap.P z
    let u₂ := direction (Gap.B z - P)
    let ur := u (Gap.r z)
    let us := u (Gap.s z)
    xProfile (Gap.t z) (Gap.r z) (Gap.s z) (Gap.s z) =
      (kappa (Gap.t z) ur us : ℂ) ∧
    xProfile (Gap.t z) (Gap.r z) (Gap.s z) (Gap.r z) = us ∧
    u (Gap.s z) = us ∧ u (Gap.r z) = ur ∧
    Gap.afterQ z - (nu b (direction P) : ℂ)*j a b = u₂ ∧
    qProfile P (Gap.t z) (Gap.r z) (Gap.s z) = u₂ - (Gap.lam z : ℂ)*qa a b ∧
    qProfile P (Gap.t z) (Gap.r z) (Gap.r z) = direction P ∧
    direction P - ((direction P).im : ℂ)*Complex.I = Gap.beforeF z ∧
    Gap.beforeF z + (-(Gap.beforeF z)) = 0 := by
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [lo],by linarith only [hi]⟩
  have hr : Gap.r z ∈ Icc (0:ℝ) 1 := by
    have hw := selected_window lo hi
    have hb := shared_angle_bounds lo hi
    exact ⟨by dsimp [Gap.r]; unfold gamma25 at hw; linarith only [hw.2.2],
      by dsimp [Gap.r]; linarith only [hb.1]⟩
  have hd : (u (Gap.s z)).im = Gap.t z * ((u (Gap.r z)).re-(u (Gap.s z)).re) :=
    endpoint_equation hz hr
  have hroot := (Atlas.selected_spec (by linarith only [lo] : 1709/10000 ≤ z) hi).2
  have hs : direction (Gap.P z) - direction (Gap.B z-Gap.P z) +
      mt (legA z) (legB z) (direction (Gap.B z-Gap.P z)-u (Gap.r z)) +
      turn (Gap.t z) (u (Gap.r z)-u (Gap.s z)) = 0 := hroot.gradient
  obtain ⟨hQ,hR,_⟩ := cumulative_balance (legB_pos hz.1).ne'
    (legs_sq hz.1.le (by linarith only [hz.2] : z ≤ 1))
    (by rw [legA_sq (by linarith only [hz.2] : z ≤ 1),legB_sq hz.1.le]; linarith only [hz.2])
    (Gap.P z) _ _ _ hd hs
  dsimp only
  refine ⟨xProfile_start hd,xProfile_end _ _ _,rfl,rfl,?_,?_,qProfile_end _ _ _,?_,by simp⟩
  · unfold Gap.afterQ Gap.lam
    exact hQ
  · exact qProfile_start hR
  · exact beforeF_return _

/-- The atoms between the three windows, in chronological order. The
continuous windows have the endpoints given by `selected_cumulative`. -/
theorem selected_atoms {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    let a := legA z
    let b := legB z
    let P := Gap.P z
    let u₂ := direction (Gap.B z - P)
    0 + (kappa (Gap.t z) (u (Gap.r z)) (u (Gap.s z)) : ℂ) =
      xProfile (Gap.t z) (Gap.r z) (Gap.s z) (Gap.s z) ∧
    u (Gap.r z) - (Gap.lam z : ℂ)*vq a b = Gap.afterQ z ∧
    Gap.afterQ z - (nu b (direction P) : ℂ)*j a b = u₂ ∧
    u₂ - (Gap.lam z : ℂ)*qa a b = qProfile P (Gap.t z) (Gap.r z) (Gap.s z) ∧
    direction P - ((direction P).im : ℂ)*Complex.I = Gap.beforeF z ∧
    Gap.beforeF z + (eta (direction P) : ℂ) = 0 := by
  obtain ⟨h₁,_,_,_,h₂,h₃,_,h₄,_⟩ := selected_cumulative lo hi
  dsimp only
  refine ⟨by simpa using h₁.symm,rfl,h₂,h₃.symm,h₄,?_⟩
  unfold Gap.beforeF eta
  apply Complex.ext <;> simp

end
end Bellman.RightPilot.Arc25
