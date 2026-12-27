import Bellman.RightPilot.Arc24.Prefix
import Bellman.RightPilot.Arc24.Left.Cells
import Bellman.RightPilot.Arc24.Left.Signs
import Bellman.RightPilot.Arc24.Left.Original
import Bellman.RightPilot.Arc24.Localized

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.PrefixPoints
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Narrow boxes for the two sides of the S24 gap crossing. -/
def leftPoint : Cell :=
  ⟨⟨20726900000000,20726900000000⟩, ⟨29282672527162,29282678527162⟩,
    ⟨16981593038462,16981595038462⟩,⟨0,0⟩⟩

def rightPoint : Cell :=
  ⟨⟨20727000000000,20727000000000⟩, ⟨29282949738002,29282955738002⟩,
    ⟨16981442104050,16981444104050⟩,⟨0,0⟩⟩

def leftQ : Cell.Preconditioner :=
  !![93393959/40000000, -287486561/500000000, 0;
     99272439/250000000, 544112057/1000000000, 0; 0,0,1]

def rightQ : Cell.Preconditioner :=
  !![2334883959/1000000000, -574977169/1000000000, 0;
     99269283/250000000, 272057853/500000000, 0; 0,0,1]

open private localized nested from Bellman.RightPilot.Arc24.Left.Cells

private theorem left_check :
    Box.check Equations.residual leftPoint leftQ = some true ∧
    nested leftPoint = true ∧
    (Band.encloses leftPoint Prefix.term).map (fun J => decide (0 < J.lo)) = some true := by
  decide +kernel

private theorem right_check :
    Box.check Equations.residual rightPoint rightQ = some true ∧
    nested rightPoint = true ∧
    (Band.encloses rightPoint Prefix.term).map (fun J => decide (J.hi < 0)) = some true := by
  decide +kernel

private theorem enclosed {c : Cell} {f : Formula} {J : GridInterval}
    (he : Band.encloses c f = some J) {z : ℝ} (hz : z ∈ Left.interval)
    (ht : c.Z.Contains z) (hx : Left.selected z ∈ c.domain) :
    J.Contains (f.eval (Left.arg z)) := by
  simp only [Band.encloses,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at he
  obtain ⟨t,ht',rfl⟩ := he
  have h (i : Fin 4) :
      ((![SlopeBox.const c.Z,SlopeBox.const c.P,SlopeBox.const c.Q,SlopeBox.const c.R] :
        Fin 4 → SlopeBox (Fin 1)) i).Encloses 0 0 (Left.arg z i) (Left.arg z i) := by
    have hm := (Cell.domain_coords ht).mp hx
    fin_cases i
    · exact SlopeBox.const_sound _ ht
    · exact SlopeBox.const_sound _ hm.2.1
    · exact SlopeBox.const_sound _ hm.2.2.1
    · change (SlopeBox.const c.R : SlopeBox (Fin 1)).Encloses 0 0 0 0
      exact SlopeBox.const_sound _ ((Left.forces hz).2.2 ▸ hm.2.2.2)
  exact (Formula.sound h ht').1

theorem left_sign : 0 < Prefix.gap (207269/1000000) (Left.selected (207269/1000000) 0)
    (Left.selected (207269/1000000) 1) := by
  have hz : (207269/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  have ht : leftPoint.Z.Contains (207269/1000000:ℝ) := by
    norm_num [GridInterval.contains_iff,leftPoint,GridInterval.scale]
  have hx := localized left_check.1 left_check.2.1 hz ht
  cases he : Band.encloses leftPoint Prefix.term with
  | none => simpa [he] using left_check.2.2
  | some J =>
    have hp : 0 < J.lo := by simpa [he] using left_check.2.2
    have hb := GridInterval.contains_iff.mp (enclosed he hz ht hx)
    have hp' : 0 < (J.lo:ℝ) / (GridInterval.scale:ℝ) :=
      div_pos (by exact_mod_cast hp) GridInterval.grid_positive
    have hv : 0 < Prefix.term.eval (Left.arg (207269/1000000)) := hp'.trans_le hb.1
    rw [Left.arg, Prefix.term_eval (Left.ranges hz).1 (Left.ranges hz).2] at hv
    exact hv

theorem right_sign : Prefix.gap (207270/1000000) (Left.selected (207270/1000000) 0)
    (Left.selected (207270/1000000) 1) < 0 := by
  have hz : (207270/1000000:ℝ) ∈ Left.interval := by norm_num [Left.interval,mem_Icc]
  have ht : rightPoint.Z.Contains (207270/1000000:ℝ) := by
    norm_num [GridInterval.contains_iff,rightPoint,GridInterval.scale]
  have hx := localized right_check.1 right_check.2.1 hz ht
  cases he : Band.encloses rightPoint Prefix.term with
  | none => simpa [he] using right_check.2.2
  | some J =>
    have hp : J.hi < 0 := by simpa [he] using right_check.2.2
    have hb := GridInterval.contains_iff.mp (enclosed he hz ht hx)
    have hp' : (J.hi:ℝ) / (GridInterval.scale:ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hp) GridInterval.grid_positive
    have hv : Prefix.term.eval (Left.arg (207270/1000000)) < 0 := hb.2.trans_lt hp'
    rw [Left.arg, Prefix.term_eval (Left.ranges hz).1 (Left.ranges hz).2] at hv
    exact hv

end Bellman.RightPilot.Arc24.PrefixPoints
