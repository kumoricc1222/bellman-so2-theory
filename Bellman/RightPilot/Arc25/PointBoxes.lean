import Bellman.RightPilot.Arc25.Roots135

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

/-- Narrow enclosures at the two comparison parameters. Centres are
proposals rounded to 14 decimals, radii are 1/10^7. -/
def leftPoint : Cell :=
  ⟨⟨23770000000000,23770000000000⟩, ⟨-71908934153830,-71908914153830⟩,
    ⟨-22470857755287,-22470837755287⟩,
    ⟨11427653791771,11427673791771⟩⟩

theorem leftRoot : leftPoint.UniqueRoot :=
  Cell.rootCheck_sound (Q := pre140) (by decide +kernel)

def rightPoint : Cell :=
  ⟨⟨23800000000000,23800000000000⟩, ⟨-71899028623727,-71899008623727⟩,
    ⟨-22458971773466,-22458951773466⟩,
    ⟨11373653837238,11373673837238⟩⟩

theorem rightRoot : rightPoint.UniqueRoot :=
  Cell.rootCheck_sound (Q := pre140) (by decide +kernel)

def nested (a b : GridInterval) := a.lo ≥ b.lo ∧ a.hi ≤ b.hi
instance (a b : GridInterval) : Decidable (nested a b) := by unfold nested; infer_instance

theorem nested_mem {a b : GridInterval} (h : nested a b) {x : ℝ} (hx : a.Contains x) :
    b.Contains x := by
  rw [GridInterval.contains_iff] at hx ⊢
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) GridInterval.grid_positive.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2) GridInterval.grid_positive.le)⟩

theorem point_in_parent {c : Cell} (h : nested c.Z cell140.Z ∧ nested c.P cell140.P ∧
    nested c.Q cell140.Q ∧ nested c.R cell140.R) {z p q r : ℝ}
    (hx : c.Contains z p q r) : cell140.Contains z p q r :=
  ⟨nested_mem h.1 hx.1, nested_mem h.2.1 hx.2.1,
   nested_mem h.2.2.1 hx.2.2.1, nested_mem h.2.2.2 hx.2.2.2⟩

end Bellman.RightPilot.Arc25.Atlas
