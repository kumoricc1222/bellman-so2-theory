import Bellman.RightPilot.Continue25.Exact
import Bellman.RightPilot.Continue25.EdgeProfile

open Set Bellman.SO2
namespace Bellman.RightPilot
open Arc25.Atlas

namespace Continue25

/-- The same selected branch attains the minimum up to the transition
where the three-segment path first attains it too. -/
theorem arc_to_crossing {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ crossing) :
    Solves z (arcPath z) (arcLength z) := by
  rcases le_total z (221/1000) with h|h
  · have h0 : 21/100 ≤ z := by linarith only [lo]
    have h1 : z ≤ 119/500 := by linarith only [h]
    have h2 : z ≤ 237/1000 := by linarith only [h]
    obtain ⟨hp,hm⟩ := finite_gates lo h2
    obtain ⟨⟨a,b,c,d⟩,disk⟩ := profiles_edge lo h1
    obtain ⟨hr,hc,_,he⟩ := selected_upper (by linarith only [lo] : 87/500 ≤ z) h1
    exact solves h0 h2 hp (direct h0 h1 ⟨a,b,c,d⟩ disk) hm _ hr hc he
  · exact exact_arc h hi

end Continue25

theorem solution_from_1707_8000 {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution25 z).1 (solution25 z).2 := by
  rcases le_total z crossing with h|h
  · simpa only [solution25, if_pos h] using Continue25.arc_to_crossing lo h
  · exact solution_from_237_1000 (by linarith only [h,crossing_spec.1.1]) hi

end Bellman.RightPilot
