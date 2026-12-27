import Bellman.RightPilot.Arc23.Events
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Set Real
namespace Bellman.RightPilot.Arc23.Events
noncomputable section

/-- Range covering both isolated roots and the extension in S23 §5. -/
def slab := Icc (2072/10000 : ℝ) (20727/100000)

theorem active_sub : Icc left right ⊆ slab :=
  Icc_subset_Icc (by linarith only [left_spec.1.1]) (by linarith only [right_spec.1.2])

def B (z : ℝ) := 1-6*z+20*z^2-16*z^3
def D2 (z : ℝ) := 1-8*z+24*z^2-16*z^3
def E2 (z : ℝ) := (2*z-1)*(32*z^3-40*z^2+10*z-1)
def W (z : ℝ) := 32*z^3-64*z^2+36*z-5
def T (z : ℝ) := -z*(32*z^3-56*z^2+34*z-9)
def U (z : ℝ) := T z - (1-z)*√(E2 z)
def K (z : ℝ) := B z + 2*(1-z)*W z
def aux (z : ℝ) := 16*z^3-28*z^2+15*z-2

/-- The first radical rationalization uses F + H sqrt(E²). -/
def F (z : ℝ) := (2*z-1)*(32*z^3-48*z^2+22*z-1)
def H (z : ℝ) := 2*(4*z^2-5*z+2)
def FN (z : ℝ) := 768*z^5-2176*z^4+2272*z^3-1076*z^2+230*z-19
def HN (z : ℝ) := -(2*z-1)*(16*z^2-28*z+9)

structure Bounds (z : ℝ) : Prop where
  pos : 0 < z
  hi : z < 1/4
  b : 0 < B z
  d : 0 < D2 z
  e : 0 < E2 z
  w : W z < 0
  cone : B z < U z
  aux_pos : 0 < aux z
  f : F z < 0
  h : 0 < H z
  fn : FN z < 0
  hn : 0 < HN z

set_option maxHeartbeats 1200000 in
theorem bounds {z : ℝ} (hz : z ∈ slab) : Bounds z := by
  obtain ⟨lo,hi⟩ := hz
  have hx : (1709/10000:ℝ) ≤ 1-4*z := by linarith only [hi]
  have hy : 1-4*z ≤ (1712/10000:ℝ) := by linarith only [lo]
  have h0 : (0:ℝ) ≤ 1709/10000 := by norm_num
  have m2 := pow_le_pow_left₀ h0 hx 2
  have M2 := pow_le_pow_left₀ (h0.trans hx) hy 2
  have m3 := pow_le_pow_left₀ h0 hx 3
  have M3 := pow_le_pow_left₀ (h0.trans hx) hy 3
  have m4 := pow_le_pow_left₀ h0 hx 4
  have M4 := pow_le_pow_left₀ (h0.trans hx) hy 4
  have m5 := pow_le_pow_left₀ h0 hx 5
  have M5 := pow_le_pow_left₀ (h0.trans hx) hy 5
  ring_nf at m2 m3 m4 m5 M2 M3 M4 M5
  have hb : B z ≤ 474/1000 := by
    unfold B
    ring_nf
    linarith only [hx,M2,M3]
  have ht : 844/1000 ≤ T z := by
    unfold T
    ring_nf
    linarith only [hy,M2,M3,M4]
  have he : E2 z ≤ (460/1000)^2 := by
    unfold E2
    ring_nf
    linarith only [hx,M3,M4]
  have hes : √(E2 z) ≤ 460/1000 := sqrt_le_iff.mpr ⟨by norm_num,he⟩
  have hmul := mul_le_mul (show 1-z ≤ 793/1000 by linarith only [lo]) hes
    (sqrt_nonneg _) (by norm_num)
  refine ⟨by linarith only [lo],by linarith only [hi],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold B
    ring_nf
    linarith only [hy,m2,m3]
  · unfold D2
    ring_nf
    linarith only [hy,m2,m3]
  · unfold E2
    ring_nf
    linarith only [hy,m3,m4]
  · unfold W
    ring_nf
    linarith only [hx,m2,m3]
  · unfold U
    linarith only [hb,ht,hmul]
  · unfold aux
    ring_nf
    linarith only [hy,M2,M3]
  · unfold F
    ring_nf
    linarith only [hx,M2,M3,M4]
  · unfold H
    ring_nf
    linarith only [hx,m2]
  · unfold FN
    ring_nf
    linarith only [hy,m2,m3,m4,m5]
  · unfold HN
    ring_nf
    linarith only [hx,m2,m3]

end
end Bellman.RightPilot.Arc23.Events
