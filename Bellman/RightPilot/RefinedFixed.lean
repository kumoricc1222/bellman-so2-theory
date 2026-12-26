import Bellman.RightPilot.RefinedFixed0
import Bellman.RightPilot.RefinedFixed1
import Bellman.RightPilot.RefinedFixed2
import Bellman.RightPilot.RefinedFixed3

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined

/-- Each fixed order obtains one common weight vector for every cut. -/
theorem certified {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Certified z := by
  intro g hg
  change Pass g z
  interval_cases g
  · exact Fixed.group0 lo hi
  · exact Fixed.group1 lo hi
  · exact Fixed.group2 lo hi
  · exact Fixed.group3 lo hi
  · exact Fixed.group4 lo hi
  · exact Fixed.group5 lo hi
  · exact Fixed.group6 lo hi
  · exact Fixed.group7 lo hi
  · exact Fixed.group8 lo hi
  · exact Fixed.group9 lo hi
  · exact Fixed.group10 lo hi
  · exact Fixed.group11 lo hi

theorem angle_bound {z : ℝ} (hi : z ≤ 6/25) : S28.theta z ≤ 513/1000 :=
  (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hi)).trans (theta_cap le_rfl zEvent_mem_slab.1)

/-- Only the moving weights remain once the twelve families of gates
and the mass bound have been checked. -/
theorem solve_of_angles {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (sm : ∀ σ ∈ Icc (0:ℝ) (1/100), ∃ w, ValidWeights z σ w)
    (lg : ∀ σ ∈ Icc (1/100:ℝ) (513/1000), ∃ w, ValidWeights z σ w) :
    Solves z (zPath z) (totalLength z) := by
  apply solve_of_certificates (by linarith) (by linarith) _ (certified lo hi)
  · intro σ h
    rcases le_total σ (1/100) with a | a
    · exact sm σ ⟨h.1,a⟩
    · exact lg σ ⟨a,h.2.trans (angle_bound hi)⟩
  · obtain ⟨h,k⟩ := mass_cap lo hi
    linarith only [h,k]

end Bellman.RightPilot.Refined
