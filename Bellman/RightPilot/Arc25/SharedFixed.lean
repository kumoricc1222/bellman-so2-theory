import Bellman.RightPilot.Arc25.PriceCaps
import Bellman.RightPilot.Arc25.FixedEasy
import Bellman.RightPilot.Arc25.FixedTight
import Bellman.RightPilot.RefinedFixed

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

theorem fixed_six {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (cap : PriceCaps z) : Refined.FixedAt z (jointMass z) 6 := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  exact Fixed.tight_group6 hz (by push_cast; exact lo) (by push_cast; exact hi)
    (by push_cast; exact cap.uniform)

theorem fixed_ten {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (cap : PriceCaps z) : Refined.FixedAt z (jointMass z) 10 := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  rcases le_total z (47463/200000) with a|a
  · exact Fixed.tight_group10_0 hz (by push_cast; exact lo) (by push_cast; exact a)
      (by push_cast; exact cap.first)
  rcases le_total z (47529/200000) with b|b
  · exact Fixed.tight_group10_1 hz (by push_cast; exact a) (by push_cast; exact b)
      (by push_cast; exact cap.second a)
  rcases le_total z (47597/200000) with c|c
  · exact Fixed.tight_group10_2 hz (by push_cast; exact b) (by push_cast; exact c)
      (by push_cast; exact cap.third b)
  exact Fixed.tight_group10_3 hz (by push_cast; exact c) (by push_cast; exact hi)
    (by push_cast; exact cap.last c)

theorem all_fixed {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) (cap : PriceCaps z) :
    ∀ g < 11, Refined.FixedAt z (jointMass z) g := by
  intro g hg
  interval_cases g
  · exact Fixed.group0 lo hi
  · exact Fixed.group1 lo hi
  · exact Fixed.group2 lo hi
  · exact Fixed.group3 lo hi
  · exact Fixed.group4 lo hi
  · exact Fixed.group5 lo hi
  · exact fixed_six lo hi cap
  · exact Fixed.group7 lo hi
  · exact Fixed.group8 lo hi
  · exact Fixed.group9 lo hi
  · exact fixed_ten lo hi cap

theorem shared_of_angles {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (h : ArcDecreasing)
    (sm : ∀ σ ∈ Icc (0:ℝ) (1/100), ∃ w, ValidWeights z σ w)
    (lg : ∀ σ ∈ Icc (1/100:ℝ) (513/1000), ∃ w, ValidWeights z σ w) :
    Solves z (Atlas.shorter z) (min (Atlas.arcLength z) (totalLength z)) := by
  apply solve_shared_of_certificates lo hi (all_fixed lo hi (price_caps h lo hi))
  intro σ hσ
  rcases le_total σ (1/100) with a | a
  · exact sm σ ⟨hσ.1,a⟩
  · exact lg σ ⟨a,hσ.2.trans (Refined.angle_bound (by linarith only [hi]))⟩

end Bellman.RightPilot.Arc25
