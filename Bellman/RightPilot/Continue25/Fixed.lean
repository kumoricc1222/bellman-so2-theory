import Bellman.RightPilot.Continue25.FixedData0
import Bellman.RightPilot.Continue25.FixedData1
import Bellman.RightPilot.Continue25.FixedData2
import Bellman.RightPilot.Continue25.FixedData3
import Bellman.RightPilot.Continue25.FixedData4

open Set Bellman.SO2 Bellman.RightPilot.Refined
namespace Bellman.RightPilot.Continue25.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

/-- All cuts of group 0, under the applicable mass ceilings. -/
theorem fixed_group0 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 0) : FixedAt z M 0 := by
  by_cases h0 : z ≤ ((9141/40000 : ℚ) : ℝ)
  · exact row0_0 hz lo h0 (hm ((21/100 : ℚ), (9141/40000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h0)
  · exact row0_1 hz (lt_of_not_ge h0).le hi (hm ((9141/40000 : ℚ), (237/1000 : ℚ), (2105553/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le hi)

/-- All cuts of group 1, under the applicable mass ceilings. -/
theorem fixed_group1 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 1) : FixedAt z M 1 := by
  by_cases h0 : z ≤ ((9341/40000 : ℚ) : ℝ)
  · exact row1_0 hz lo h0 (hm ((21/100 : ℚ), (9341/40000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h0)
  · exact row1_1 hz (lt_of_not_ge h0).le hi (hm ((9341/40000 : ℚ), (237/1000 : ℚ), (210093/100000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le hi)

/-- All cuts of group 2, under the applicable mass ceilings. -/
theorem fixed_group2 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 2) : FixedAt z M 2 := by
  by_cases h0 : z ≤ ((9297/40000 : ℚ) : ℝ)
  · exact row2_0 hz lo h0 (hm ((21/100 : ℚ), (9297/40000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h0)
  · exact row2_1 hz (lt_of_not_ge h0).le hi (hm ((9297/40000 : ℚ), (237/1000 : ℚ), (2101933/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le hi)

/-- All cuts of group 3, under the applicable mass ceilings. -/
theorem fixed_group3 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 3) : FixedAt z M 3 := by
  by_cases h0 : z ≤ ((9013/40000 : ℚ) : ℝ)
  · exact row3_0 hz lo h0 (hm ((21/100 : ℚ), (9013/40000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h0)
  · by_cases h1 : z ≤ ((9377/40000 : ℚ) : ℝ)
    · exact row3_1 hz (lt_of_not_ge h0).le h1 (hm ((9013/40000 : ℚ), (9377/40000 : ℚ), (421719/200000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le h1)
    · exact row3_2 hz (lt_of_not_ge h1).le hi (hm ((9377/40000 : ℚ), (237/1000 : ℚ), (1050057/500000 : ℚ)) (by decide +kernel) (lt_of_not_ge h1).le hi)

/-- All cuts of group 4, under the applicable mass ceilings. -/
theorem fixed_group4 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 4) : FixedAt z M 4 := by
  exact row4_0 hz lo hi (hm ((21/100 : ℚ), (237/1000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo hi)

/-- All cuts of group 5, under the applicable mass ceilings. -/
theorem fixed_group5 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 5) : FixedAt z M 5 := by
  exact row5_0 hz lo hi (hm ((21/100 : ℚ), (237/1000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo hi)

/-- All cuts of group 6, under the applicable mass ceilings. -/
theorem fixed_group6 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 6) : FixedAt z M 6 := by
  by_cases h0 : z ≤ ((9277/40000 : ℚ) : ℝ)
  · by_cases h1 : z ≤ ((1797/8000 : ℚ) : ℝ)
    · by_cases h2 : z ≤ ((8641/40000 : ℚ) : ℝ)
      · exact row6_0 hz lo h2 (hm ((21/100 : ℚ), (8641/40000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h2)
      · by_cases h3 : z ≤ ((8833/40000 : ℚ) : ℝ)
        · exact row6_1 hz (lt_of_not_ge h2).le h3 (hm ((8641/40000 : ℚ), (8833/40000 : ℚ), (2117823/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h2).le h3)
        · exact row6_2 hz (lt_of_not_ge h3).le h1 (hm ((8833/40000 : ℚ), (1797/8000 : ℚ), (2112987/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h3).le h1)
    · by_cases h2 : z ≤ ((1821/8000 : ℚ) : ℝ)
      · exact row6_3 hz (lt_of_not_ge h1).le h2 (hm ((1797/8000 : ℚ), (1821/8000 : ℚ), (210927/100000 : ℚ)) (by decide +kernel) (lt_of_not_ge h1).le h2)
      · by_cases h3 : z ≤ ((9201/40000 : ℚ) : ℝ)
        · exact row6_4 hz (lt_of_not_ge h2).le h3 (hm ((1821/8000 : ℚ), (9201/40000 : ℚ), (1053201/500000 : ℚ)) (by decide +kernel) (lt_of_not_ge h2).le h3)
        · exact row6_5 hz (lt_of_not_ge h3).le h0 (hm ((9201/40000 : ℚ), (9277/40000 : ℚ), (2104149/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h3).le h0)
  · by_cases h1 : z ≤ ((9421/40000 : ℚ) : ℝ)
    · by_cases h2 : z ≤ ((9337/40000 : ℚ) : ℝ)
      · exact row6_6 hz (lt_of_not_ge h0).le h2 (hm ((9277/40000 : ℚ), (9337/40000 : ℚ), (262799/125000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le h2)
      · by_cases h3 : z ≤ ((1877/8000 : ℚ) : ℝ)
        · exact row6_7 hz (lt_of_not_ge h2).le h3 (hm ((9337/40000 : ℚ), (1877/8000 : ℚ), (2101021/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h2).le h3)
        · exact row6_8 hz (lt_of_not_ge h3).le h1 (hm ((1877/8000 : ℚ), (9421/40000 : ℚ), (1049967/500000 : ℚ)) (by decide +kernel) (lt_of_not_ge h3).le h1)
    · by_cases h2 : z ≤ ((9453/40000 : ℚ) : ℝ)
      · exact row6_9 hz (lt_of_not_ge h1).le h2 (hm ((9421/40000 : ℚ), (9453/40000 : ℚ), (524781/250000 : ℚ)) (by decide +kernel) (lt_of_not_ge h1).le h2)
      · by_cases h3 : z ≤ ((9477/40000 : ℚ) : ℝ)
        · exact row6_10 hz (lt_of_not_ge h2).le h3 (hm ((9453/40000 : ℚ), (9477/40000 : ℚ), (2098409/1000000 : ℚ)) (by decide +kernel) (lt_of_not_ge h2).le h3)
        · exact row6_11 hz (lt_of_not_ge h3).le hi (hm ((9477/40000 : ℚ), (237/1000 : ℚ), (16783/8000 : ℚ)) (by decide +kernel) (lt_of_not_ge h3).le hi)

/-- All cuts of group 7, under the applicable mass ceilings. -/
theorem fixed_group7 {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : CapAt z M 7) : FixedAt z M 7 := by
  by_cases h0 : z ≤ ((1877/8000 : ℚ) : ℝ)
  · exact row7_0 hz lo h0 (hm ((21/100 : ℚ), (1877/8000 : ℚ), (424807/200000 : ℚ)) (by decide +kernel) lo h0)
  · exact row7_1 hz (lt_of_not_ge h0).le hi (hm ((1877/8000 : ℚ), (237/1000 : ℚ), (1049967/500000 : ℚ)) (by decide +kernel) (lt_of_not_ge h0).le hi)

theorem fixed_all {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (lo : ((21/100 : ℚ) : ℝ) ≤ z) (hi : z ≤ ((237/1000 : ℚ) : ℝ))
    (hm : ∀ g < 8, CapAt z M g) : ∀ g < 8, FixedAt z M g := by
  intro g hg
  interval_cases g
  · exact fixed_group0 hz lo hi (hm 0 (by decide))
  · exact fixed_group1 hz lo hi (hm 1 (by decide))
  · exact fixed_group2 hz lo hi (hm 2 (by decide))
  · exact fixed_group3 hz lo hi (hm 3 (by decide))
  · exact fixed_group4 hz lo hi (hm 4 (by decide))
  · exact fixed_group5 hz lo hi (hm 5 (by decide))
  · exact fixed_group6 hz lo hi (hm 6 (by decide))
  · exact fixed_group7 hz lo hi (hm 7 (by decide))

end Bellman.RightPilot.Continue25.Fixed
