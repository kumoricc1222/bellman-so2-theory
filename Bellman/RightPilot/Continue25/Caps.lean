import Bellman.RightPilot.Continue25.FixedBase
import Bellman.RightPilot.Continue25.SweepWeight
import Bellman.RightPilot.Arc25.Gap

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25

noncomputable def arcMass (z : ℝ) := mass z (Gap.P z) (Gap.r z) (Gap.s z)

/-- Shared left-end bounds for both kinds of finite certificate. -/
def samples : List (ℚ × ℚ) := [
  (1707/8000, 1060281/500000), (8641/40000, 2117823/1000000), (867/4000, 2117083/1000000),
  (1761/8000, 2113683/1000000), (8833/40000, 2112987/1000000), (3549/16000, 528003/250000),
  (447/2000, 52759/25000), (1797/8000, 210927/100000), (3603/16000, 263591/125000),
  (9013/40000, 421719/200000), (363/1600, 2107113/1000000), (1821/8000, 1053201/500000),
  (9141/40000, 2105553/1000000), (3657/16000, 1052759/500000), (9201/40000, 2104149/1000000),
  (921/4000, 105197/50000), (1479/6400, 1051579/500000), (9277/40000, 262799/125000),
  (3711/16000, 2102381/1000000), (9297/40000, 2101933/1000000), (7449/32000, 262701/125000),
  (9337/40000, 2101021/1000000), (9341/40000, 210093/100000), (1869/8000, 2100839/1000000),
  (14979/64000, 262557/125000), (9377/40000, 1050057/500000), (7503/32000, 84003/40000),
  (1877/8000, 1049967/500000), (15033/64000, 1049847/500000), (753/3200, 419863/200000),
  (9421/40000, 524781/250000), (15087/64000, 2098937/1000000), (30201/128000, 524687/250000),
  (7557/32000, 2098559/1000000), (9453/40000, 2098409/1000000), (6051/25600, 2098371/1000000),
  (15141/64000, 2098183/1000000), (30309/128000, 524499/250000), (12129/51200, 1048951/500000),
  (9477/40000, 16783/8000)]

/-- For a window starting below 1707/8000 only its intersection with
the claimed range matters. No mass estimate at z = 0.21 is assumed. -/
def covered (l t : ℚ) : Bool := samples.any fun p =>
  decide (21/100 ≤ p.1 ∧ (p.1 ≤ l ∨ p.1 ≤ 1707/8000) ∧ p.2 ≤ t)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fixed_covered :
    ∀ g : Fin 8, ∀ r ∈ Fixed.cuts g.val, covered r.1 r.2.2 = true := by
  decide +kernel

theorem sweep_covered :
    ∀ i : Fin 90, covered (rows i).Z.lo (rows i).weightSum = true := by
  decide +kernel

def SampleBounds : Prop :=
  ∀ p ∈ samples, arcMass (p.1:ℝ) < (p.2:ℝ)

theorem covered_limit (samples_ok : SampleBounds)
    (anti : AntitoneOn arcMass (Icc (21/100:ℝ) (237/1000)))
    {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 237/1000)
    {l t : ℚ} (hc : covered l t = true) (hl : (l:ℝ) ≤ z) : arcMass z ≤ (t:ℝ) := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp hc
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have a' : ((21/100:ℚ):ℝ) ≤ (p.1:ℝ) := by exact_mod_cast a
  push_cast at a'
  have b' : (p.1:ℝ) ≤ z := by
    rcases b with h|h
    · exact (show (p.1:ℝ) ≤ (l:ℝ) by exact_mod_cast h).trans hl
    · have e : (p.1:ℝ) ≤ ((1707/8000:ℚ):ℝ) := by exact_mod_cast h
      push_cast at e
      exact e.trans lo
  exact (anti ⟨a',b'.trans hi⟩ ⟨a'.trans b',hi⟩ b').trans
    ((samples_ok _ hp).le.trans (show (p.2:ℝ) ≤ (t:ℝ) by exact_mod_cast c))

theorem price_bounds (samples_ok : SampleBounds)
    (anti : AntitoneOn arcMass (Icc (21/100:ℝ) (237/1000)))
    {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 237/1000) :
    (∀ g < 8, Fixed.CapAt z (arcMass z) g) ∧
    (∀ i : Fin 90, (rows i).Z.Contains z → arcMass z ≤ (rows i).weightSum) := by
  constructor
  · intro g hg p hp hl _
    exact covered_limit samples_ok anti lo hi (fixed_covered ⟨g,hg⟩ p hp) hl
  · exact fun i hz => covered_limit samples_ok anti lo hi (sweep_covered i) hz.1

end Bellman.RightPilot.Continue25
