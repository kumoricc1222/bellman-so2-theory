import Bellman.RightPilot.Arc25.FixedTightData0
import Bellman.RightPilot.Arc25.FixedTightData1
import Bellman.RightPilot.Arc25.FixedTightData2
import Bellman.RightPilot.Arc25.FixedTightData3
import Bellman.RightPilot.Arc25.FixedTightData4

open Set Bellman.SO2 Bellman.RightPilot.Refined
namespace Bellman.RightPilot.Arc25.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem tight_group6 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((237/1000 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((119/500 : ℚ) : ℝ))
    (hm : M ≤ ((1049/500 : ℚ) : ℝ)) : FixedAt z M 6 := by
  by_cases h0 : z ≤ ((47567/200000 : ℚ) : ℝ)
  · by_cases h1 : z ≤ ((47489/200000 : ℚ) : ℝ)
    · exact row6_0 hz lo h1 hm
    · by_cases h2 : z ≤ ((47539/200000 : ℚ) : ℝ)
      · exact row6_45 hz (lt_of_not_ge h1).le h2 hm
      · exact row6_70 hz (lt_of_not_ge h2).le h0 hm
  · by_cases h1 : z ≤ ((47591/200000 : ℚ) : ℝ)
    · by_cases h2 : z ≤ ((47583/200000 : ℚ) : ℝ)
      · exact row6_84 hz (lt_of_not_ge h0).le h2 hm
      · exact row6_92 hz (lt_of_not_ge h2).le h1 hm
    · by_cases h2 : z ≤ ((47597/200000 : ℚ) : ℝ)
      · exact row6_96 hz (lt_of_not_ge h1).le h2 hm
      · exact row6_99 hz (lt_of_not_ge h2).le hi hm

theorem tight_group10_0 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((237/1000 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((47463/200000 : ℚ) : ℝ))
    (hm : M ≤ ((209781/100000 : ℚ) : ℝ)) : FixedAt z M 10 := by
  by_cases h0 : z ≤ ((47441/200000 : ℚ) : ℝ)
  · by_cases h1 : z ≤ ((1897/8000 : ℚ) : ℝ)
    · exact row10_0 hz lo h1 hm
    · exact row10_13 hz (lt_of_not_ge h1).le h0 hm
  · by_cases h1 : z ≤ ((47453/200000 : ℚ) : ℝ)
    · exact row10_21 hz (lt_of_not_ge h0).le h1 hm
    · by_cases h2 : z ≤ ((47461/200000 : ℚ) : ℝ)
      · exact row10_27 hz (lt_of_not_ge h1).le h2 hm
      · exact row10_31 hz (lt_of_not_ge h2).le hi hm

theorem tight_group10_1 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((47463/200000 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((47529/200000 : ℚ) : ℝ))
    (hm : M ≤ ((2097531/1000000 : ℚ) : ℝ)) : FixedAt z M 10 := by
  by_cases h0 : z ≤ ((9501/40000 : ℚ) : ℝ)
  · by_cases h1 : z ≤ ((47487/200000 : ℚ) : ℝ)
    · exact row10_32 hz lo h1 hm
    · exact row10_44 hz (lt_of_not_ge h1).le h0 hm
  · by_cases h1 : z ≤ ((47517/200000 : ℚ) : ℝ)
    · exact row10_53 hz (lt_of_not_ge h0).le h1 hm
    · by_cases h2 : z ≤ ((1901/8000 : ℚ) : ℝ)
      · exact row10_59 hz (lt_of_not_ge h1).le h2 hm
      · exact row10_63 hz (lt_of_not_ge h2).le hi hm

theorem tight_group10_2 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((47529/200000 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((47597/200000 : ℚ) : ℝ))
    (hm : M ≤ ((2097239/1000000 : ℚ) : ℝ)) : FixedAt z M 10 := by
  by_cases h0 : z ≤ ((47573/200000 : ℚ) : ℝ)
  · by_cases h1 : z ≤ ((9511/40000 : ℚ) : ℝ)
    · exact row10_65 hz lo h1 hm
    · exact row10_78 hz (lt_of_not_ge h1).le h0 hm
  · by_cases h1 : z ≤ ((9517/40000 : ℚ) : ℝ)
    · exact row10_87 hz (lt_of_not_ge h0).le h1 hm
    · by_cases h2 : z ≤ ((9519/40000 : ℚ) : ℝ)
      · exact row10_93 hz (lt_of_not_ge h1).le h2 hm
      · exact row10_98 hz (lt_of_not_ge h2).le hi hm

theorem tight_group10_3 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((47597/200000 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((119/500 : ℚ) : ℝ))
    (hm : M ≤ ((104847/50000 : ℚ) : ℝ)) : FixedAt z M 10 := by
  exact row10_99 hz lo hi hm

end Bellman.RightPilot.Arc25.Fixed
