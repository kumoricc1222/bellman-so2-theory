import Bellman.RightPilot.RefinedLargeData0
import Bellman.RightPilot.RefinedLargeData10
import Bellman.RightPilot.RefinedLargeData20
import Bellman.RightPilot.RefinedLargeData30
import Bellman.RightPilot.RefinedLargeData40
import Bellman.RightPilot.RefinedLargeData50
import Bellman.RightPilot.RefinedLargeData60
import Bellman.RightPilot.RefinedLargeData70
import Bellman.RightPilot.RefinedLargeData80
import Bellman.RightPilot.RefinedLargeData90
import Bellman.RightPilot.RefinedLargeData100
import Bellman.RightPilot.RefinedLargeData110
import Bellman.RightPilot.RefinedLargeData120
import Bellman.RightPilot.RefinedLargeData130
import Bellman.RightPilot.RefinedLargeData140
import Bellman.RightPilot.RefinedLargeData150
import Bellman.RightPilot.RefinedLargeData160
import Bellman.RightPilot.RefinedLargeData170
import Bellman.RightPilot.RefinedLargeData180
import Bellman.RightPilot.RefinedLargeData190
open Bellman.SO2.S26 Bellman.RightPilot
namespace Bellman.RightPilot.RefinedLarge
theorem merge_0_20 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1 / 100 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((742973697989 / 50000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((609497209997 / 50000000000000 : ℚ) : ℝ)
  · exact Data.cover_0_10 za zb sl h
  · exact Data.cover_10_20 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_30_50 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1811361584103 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((2691588029073 / 100000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((1104019831807 / 50000000000000 : ℚ) : ℝ)
  · exact Data.cover_30_40 za zb sl h
  · exact Data.cover_40_50 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_20_50 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((742973697989 / 50000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((2691588029073 / 100000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((1811361584103 / 100000000000000 : ℚ) : ℝ)
  · exact Data.cover_20_30 za zb sl h
  · exact merge_30_50 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_0_50 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1 / 100 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((2691588029073 / 100000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((742973697989 / 50000000000000 : ℚ) : ℝ)
  · exact merge_0_20 za zb sl h
  · exact merge_20_50 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_50_70 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((2691588029073 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((3905818577 / 97656250000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((656206157673 / 20000000000000 : ℚ) : ℝ)
  · exact Data.cover_50_60 za zb sl h
  · exact Data.cover_60_70 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_80_100 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((38089368407 / 781250000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((1811161529563 / 25000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((1188626625261 / 20000000000000 : ℚ) : ℝ)
  · exact Data.cover_80_90 za zb sl h
  · exact Data.cover_90_100 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_70_100 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((3905818577 / 97656250000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((1811161529563 / 25000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((38089368407 / 781250000000 : ℚ) : ℝ)
  · exact Data.cover_70_80 za zb sl h
  · exact merge_80_100 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_50_100 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((2691588029073 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((1811161529563 / 25000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((3905818577 / 97656250000 : ℚ) : ℝ)
  · exact merge_50_70 za zb sl h
  · exact merge_70_100 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_0_100 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1 / 100 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((1811161529563 / 25000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((2691588029073 / 100000000000000 : ℚ) : ℝ)
  · exact merge_0_50 za zb sl h
  · exact merge_50_100 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_100_120 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1811161529563 / 25000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((10765163034201 / 100000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((4415591596493 / 50000000000000 : ℚ) : ℝ)
  · exact Data.cover_100_110 za zb sl h
  · exact Data.cover_110_120 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_130_150 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((524906946761 / 4000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((9749801383381 / 50000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((7998232988977 / 50000000000000 : ℚ) : ℝ)
  · exact Data.cover_130_140 za zb sl h
  · exact Data.cover_140_150 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_120_150 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((10765163034201 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((9749801383381 / 50000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((524906946761 / 4000000000000 : ℚ) : ℝ)
  · exact Data.cover_120_130 za zb sl h
  · exact merge_130_150 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_100_150 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1811161529563 / 25000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((9749801383381 / 50000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((10765163034201 / 100000000000000 : ℚ) : ℝ)
  · exact merge_100_120 za zb sl h
  · exact merge_120_150 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_150_170 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((9749801383381 / 50000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((28975383953883 / 100000000000000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((23769906964797 / 100000000000000 : ℚ) : ℝ)
  · exact Data.cover_150_160 za zb sl h
  · exact Data.cover_160_170 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_180_199 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((35320831356989 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((513 / 1000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((8611179266749 / 20000000000000 : ℚ) : ℝ)
  · exact Data.cover_180_190 za zb sl h
  · exact Data.cover_190_199 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_170_199 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((28975383953883 / 100000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((513 / 1000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((35320831356989 / 100000000000000 : ℚ) : ℝ)
  · exact Data.cover_170_180 za zb sl h
  · exact merge_180_199 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_150_199 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((9749801383381 / 50000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((513 / 1000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((28975383953883 / 100000000000000 : ℚ) : ℝ)
  · exact merge_150_170 za zb sl h
  · exact merge_170_199 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem merge_100_199 {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1811161529563 / 25000000000000 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((513 / 1000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((9749801383381 / 50000000000000 : ℚ) : ℝ)
  · exact merge_100_150 za zb sl h
  · exact merge_150_199 za zb (le_of_lt (lt_of_not_ge h)) sh
theorem refined_large_exists {z σ : ℝ} (za : 119/500 ≤ z) (zb : z ≤ 6/25)
    (sl : ((1 / 100 : ℚ) : ℝ) ≤ σ) (sh : σ ≤ ((513 / 1000 : ℚ) : ℝ)) :
    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by
  by_cases h : σ ≤ ((1811161529563 / 25000000000000 : ℚ) : ℝ)
  · exact merge_0_100 za zb sl h
  · exact merge_100_199 za zb (le_of_lt (lt_of_not_ge h)) sh
end Bellman.RightPilot.RefinedLarge
