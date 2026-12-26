import Bellman.SO2.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set
namespace Bellman.RightPilot.Arc25.SmallMiddleReal

private theorem prod {x y a b c d : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : x*y ∈ Icc (a*c) (b*d) :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1), mul_le_mul hx.2 hy.2
    (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩

/-- Either component of the moving split: no independent interval
subtraction of its value at zero is needed. -/
private theorem delta {q d e c r : ℝ} (he : e ∈ Icc (48422/100000:ℝ) (48738/100000))
    (hc : c ∈ Icc (9999/10000:ℝ) 1) (hq : q ∈ Icc e (516/1000))
    (hd : d ∈ Icc 0 (15/1000)) (hr : r ∈ Icc 0 (1/100)) :
    (c*(q+d)-e ∈ Icc (-1/10000:ℝ) (5/100)) ∧
    r*(q+d) ∈ Icc 0 (6/1000) := by
  have h := show q+d ∈ Icc e (531/1000) from
    ⟨by linarith only [hq.1,hd.1],by linarith only [hq.2,hd.2]⟩
  have he0 : 0 ≤ e := by linarith only [he.1]
  have H := prod hc h (by norm_num) he0
  have K := prod hr h le_rfl he0
  exact ⟨⟨by linarith only [H.1,he.2],by linarith only [H.2,he.1]⟩,
    by linarith only [K.1],by linarith only [K.2]⟩

theorem rectangle {x y : ℝ} (hx : x ∈ Icc 0 (243/1000:ℝ))
    (hy : y ∈ Icc 0 (9695/10000:ℝ)) : ‖(⟨x,y⟩ : ℂ)‖ ≤ 1 := by
  have h := pow_le_pow_left₀ hx.1 hx.2 2
  have k := pow_le_pow_left₀ hy.1 hy.2 2
  have sq : ‖(⟨x,y⟩ : ℂ)‖^2 = x*x+y*y := by rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [h,k,sq]

/- Middle group in a common sign convention. The initial vector for
mask 255 has length one, bounding the vertical coordinate without
independently enclosing its cancelling terms. -/
set_option maxHeartbeats 1800000 in
theorem estimate {a b z σ l t e c s : ℝ}
    (ha : a ∈ Icc (87/100:ℝ) (8735/10000)) (hb : b ∈ Icc (48/100:ℝ) (50/100))
    (hz : z ∈ Icc (237/1000:ℝ) (119/500)) (hs : σ ∈ Icc (0:ℝ) (1/100))
    (hl : l ∈ Icc (92425/100000:ℝ) (93491/100000)) (ht : t ∈ Icc (58084/100000:ℝ) (58728/100000))
    (he : e ∈ Icc (48422/100000:ℝ) (48738/100000)) (he' : 255/1000 ≤ 2*e-(1-z)*l)
    (hc : c ∈ Icc (9999/10000:ℝ) 1) (hr : s ∈ Icc (0:ℝ) (1/100))
    (hsplit : e ≤ a*t) (hx : (1-z)*l-e ≤ 23475/100000)
    (hunit : ((1-z)*l-2*e)^2 + (a*b*l+2*b*t)^2 = 1) :
    let X := (1-z)*(l+11/20*σ) - b*s*(t+29/20*σ)
    let Y := a*b*(l+11/20*σ) + b*c*(t+29/20*σ) + b*(t-3/2*σ)
    ‖(⟨X-(e-11/50*σ),Y⟩ : ℂ)‖ ≤ 1 ∧
    ‖(⟨X-a*c*(t+29/20*σ),Y-a*s*(t+29/20*σ)⟩ : ℂ)‖ ≤ 1 ∧
    ‖(⟨X-c*(e+a*(29/20)*σ),Y-s*(e+a*(29/20)*σ)⟩ : ℂ)‖ ≤ 1 := by
  have hz' : 1-z ∈ Icc (762/1000:ℝ) (763/1000) :=
    ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  have x0 := (prod hz' hl (by norm_num) (by norm_num)).1
  have ab := prod ha hb (by norm_num) (by norm_num)
  have y0 : 1/2 ≤ a*b*l+2*b*t := by
    have h := prod ab hl (by norm_num) (by norm_num)
    have k := prod hb ht (by norm_num) (by norm_num)
    linarith only [h.1,k.1]
  have yu : a*b*l+2*b*t ≤ 967/1000 := by
    have k : (255/1000:ℝ) ≤ -((1-z)*l-2*e) := by linarith only [he']
    have sq := pow_le_pow_left₀ (by norm_num) k 2
    rw [neg_sq] at sq
    nlinarith only [sq,hunit,y0]
  have hu := prod hz' hs (by norm_num) le_rfl
  have hv := prod ab hs (by norm_num) le_rfl
  have hw : t+29/20*σ ∈ Icc 0 (61/100:ℝ) :=
    ⟨by linarith only [ht.1,hs.1], by linarith only [ht.2,hs.2]⟩
  have hA := prod (prod hb hr (by norm_num) le_rfl) hw (by norm_num) le_rfl
  have hB := prod hb (prod (show 1-c ∈ Icc (0:ℝ) (1/10000) from
    ⟨by linarith only [hc.2],by linarith only [hc.1]⟩) hw le_rfl le_rfl)
    (by norm_num) (by norm_num)
  have hbσ := prod hb hs (by norm_num) le_rfl
  have haσ := prod ha hs (by norm_num) le_rfl
  have hd : a*(29/20)*σ ∈ Icc 0 (15/1000:ℝ) :=
    ⟨by linarith only [haσ.1],by linarith only [haσ.2]⟩
  have he5 : e ≤ 516/1000 := by linarith only [he.2]
  have hat : a*t ≤ 516/1000 := by
    have h := prod ha ht (by norm_num) (by norm_num)
    linarith only [h.2]
  obtain ⟨hC,hD⟩ := delta he hc ⟨le_refl e,he5⟩ hd hr
  obtain ⟨hG,hJ⟩ := delta he hc ⟨hsplit,hat⟩ hd hr
  let X := (1-z)*(l+11/20*σ) - b*s*(t+29/20*σ)
  let Y := a*b*(l+11/20*σ) + b*c*(t+29/20*σ) + b*(t-3/2*σ)
  have ux : X-e ∈ Icc (1/10:ℝ) (2407/10000) := by
    dsimp only [X]
    exact ⟨by linarith only [x0,he.2,hu.1,hA.2],by linarith only [hx,hu.2,hA.1]⟩
  have vy : Y ∈ Icc (1/10:ℝ) (9695/10000) := by
    dsimp only [Y]
    exact ⟨by linarith only [y0,hv.1,hB.2,hbσ.2],by linarith only [yu,hv.2,hB.1,hbσ.1]⟩
  change ‖(⟨X-(e-11/50*σ),Y⟩ : ℂ)‖ ≤ 1 ∧
    ‖(⟨X-a*c*(t+29/20*σ),Y-a*s*(t+29/20*σ)⟩ : ℂ)‖ ≤ 1 ∧
    ‖(⟨X-c*(e+a*(29/20)*σ),Y-s*(e+a*(29/20)*σ)⟩ : ℂ)‖ ≤ 1
  refine ⟨rectangle ?_ ?_, rectangle ?_ ?_, rectangle ?_ ?_⟩
  · constructor <;> linarith only [ux.1,ux.2,hs.1,hs.2]
  · exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/10) vy.1,vy.2⟩
  · constructor <;> linarith only [ux.1,ux.2,hG.1,hG.2]
  · constructor <;> linarith only [vy.1,vy.2,hJ.1,hJ.2]
  · constructor <;> linarith only [ux.1,ux.2,hC.1,hC.2]
  · constructor <;> linarith only [vy.1,vy.2,hD.1,hD.2]

end Bellman.RightPilot.Arc25.SmallMiddleReal

