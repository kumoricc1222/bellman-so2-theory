import Bellman.SO2.S26.ZPath
import Mathlib.Topology.Order.OrderClosed

open Set Filter Bellman.SO2 Bellman.SO2.S26
open scoped Topology
namespace Bellman.RightPilot.Arc25

private theorem continuousAt_F_z {z : ℝ} (hz : 0 < z) (hz' : z < 3/4) (y : ℝ) :
    ContinuousAt (fun t => F t y) z := by
  have hz1 : z ≤ 1 := by linarith
  have ha : A0 z y ≠ 0 := (A0_pos hz hz1 y).ne'
  have hb : B0 z y ≠ 0 := (B0_pos hz hz' y).ne'
  have hA : ContinuousAt (fun t => A0 t y) z := by unfold A0 d legA; fun_prop
  have hB : ContinuousAt (fun t => B0 t y) z := by unfold B0 k legA; fun_prop
  have hn : ContinuousAt (fun t : ℝ => 2*t*y) z := by fun_prop
  have hm : ContinuousAt (fun t => y-legA t*k t) z := by unfold k legA; fun_prop
  exact (hn.div hA ha).add (hm.div hB hb)

/-- The unique zero varies continuously in the open parameter range. -/
theorem yRoot_continuousAt {z : ℝ} (hz : 0 < z) (hz' : z < 3/4) :
    ContinuousAt yRoot z := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hf : F z b < 0 := by
      rw [← (yRoot_spec hz hz').2]
      exact F_strictMono hz hz' hb
    have he : ∀ᶠ t in 𝓝 z, F t b < 0 :=
      (continuousAt_F_z hz hz' b).eventually_lt continuousAt_const hf
    filter_upwards [he, eventually_gt_nhds hz, eventually_lt_nhds hz'] with t ht h0 h1
    exact (F_strictMono h0 h1).lt_iff_lt.mp (by rw [(yRoot_spec h0 h1).2]; exact ht)
  · intro b hb
    have hf : 0 < F z b := by
      rw [← (yRoot_spec hz hz').2]
      exact F_strictMono hz hz' hb
    have he : ∀ᶠ t in 𝓝 z, 0 < F t b :=
      continuousAt_const.eventually_lt (continuousAt_F_z hz hz' b) hf
    filter_upwards [he, eventually_gt_nhds hz, eventually_lt_nhds hz'] with t ht h0 h1
    exact (F_strictMono h0 h1).lt_iff_lt.mp (by rw [(yRoot_spec h0 h1).2]; exact ht)

theorem totalLength_continuousOn :
    ContinuousOn totalLength (Icc (2377/10000 : ℝ) (119/500)) := by
  intro z hz
  have h0 : 0 < z := by linarith only [hz.1]
  have h1 : z < 3/4 := by linarith only [hz.2]
  have hy := yRoot_continuousAt h0 h1
  have ha : ContinuousAt (fun t => A0 t (yRoot t)) z := by
    unfold A0 d legA
    fun_prop
  have hb : ContinuousAt (fun t => B0 t (yRoot t)) z := by
    unfold B0 k legA
    fun_prop
  exact ((continuousAt_const.mul ha).add hb).continuousWithinAt

end Bellman.RightPilot.Arc25
