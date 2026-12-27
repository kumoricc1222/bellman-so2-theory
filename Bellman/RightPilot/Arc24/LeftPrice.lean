import Bellman.RightPilot.Arc24.MassTerm
import Bellman.RightPilot.Arc24.PrefixEvent

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.MassCap
open Arc25
noncomputable section

open private localized from Bellman.RightPilot.Arc24.Left.Cells
open private left_check enclosed from Bellman.RightPilot.Arc24.PrefixPoints

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem price_check :
    (Band.encloses PrefixPoints.leftPoint term).map
      (fun J => decide (J.hi ≤ 212674700000000)) = some true := by decide +kernel

private theorem point_bound :
    term.eval (Left.arg (207269/1000000)) ≤ (2126747/1000000:ℝ) := by
  have hz : (207269/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  have ht : PrefixPoints.leftPoint.Z.Contains (207269/1000000:ℝ) := by
    norm_num [GridInterval.contains_iff,PrefixPoints.leftPoint,GridInterval.scale]
  have hx := localized left_check.1 left_check.2.1 hz ht
  cases he : Band.encloses PrefixPoints.leftPoint term with
  | none => simpa [he] using price_check
  | some J =>
    have hj : J.hi ≤ 212674700000000 := by simpa [he] using price_check
    have hb := GridInterval.contains_iff.mp (enclosed he hz ht hx)
    have hh : (J.hi:ℝ) / (GridInterval.scale:ℝ) ≤ 2126747/1000000 := by
      have hj' : (J.hi:ℝ) ≤ 212674700000000 := by exact_mod_cast hj
      norm_num [GridInterval.scale] at *
      linarith only [hj']
    exact hb.2.trans hh

/-- Any certified point value bounds the mass to its right on the left chart. -/
theorem left_price_of_bound {x z M : ℝ} (hx : x ∈ Left.interval) (hxz : x ≤ z)
    (hi : z ≤ 21/100) (hb : term.eval (Left.arg x) ≤ M) : Joined.mass z ≤ M := by
  have hz : z ∈ Left.interval := ⟨hx.1.trans hxz,hi⟩
  have hj : z ∈ Joined.interval := ⟨hz.1, hi.trans (by norm_num)⟩
  calc
    Joined.mass z ≤ term.eval (Left.arg z) := by
      simpa only [Joined.χ,Joined.r,Joined.of_left hz,Left.arg] using term_upper hj
    _ ≤ term.eval (Left.arg x) := (Left.decreasing_sound left_checked).antitoneOn hx hz hxz
    _ ≤ _ := hb

theorem left_price {z : ℝ} (lo : Prefix.event ≤ z) (hi : z ≤ 21/100) :
    Joined.mass z ≤ 2126747/1000000 := by
  have hp : (207269/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  exact left_price_of_bound hp ((Prefix.event_spec.1.1.le).trans lo) hi point_bound

end
end Bellman.RightPilot.Arc24.MassCap
