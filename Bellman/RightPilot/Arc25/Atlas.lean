import Bellman.RightPilot.Arc25.Data0
import Bellman.RightPilot.Arc25.Data15
import Bellman.RightPilot.Arc25.Data30
import Bellman.RightPilot.Arc25.Data45
import Bellman.RightPilot.Arc25.Data60
import Bellman.RightPilot.Arc25.Data75
import Bellman.RightPilot.Arc25.Data90
import Bellman.RightPilot.Arc25.Data105
import Bellman.RightPilot.Arc25.Data120
import Bellman.RightPilot.Arc25.Data135

open Bellman.SO2 Set
open scoped ENNReal
namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000

/-- These are the outward-rounded proposals. Membership concerns all
real inputs in each box, without selecting a center or a root. -/
def cells : List Cell := [
  cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9,
  cell10, cell11, cell12, cell13, cell14, cell15, cell16, cell17, cell18, cell19,
  cell20, cell21, cell22, cell23, cell24, cell25, cell26, cell27, cell28, cell29,
  cell30, cell31, cell32, cell33, cell34, cell35, cell36, cell37, cell38, cell39,
  cell40, cell41, cell42, cell43, cell44, cell45, cell46, cell47, cell48, cell49,
  cell50, cell51, cell52, cell53, cell54, cell55, cell56, cell57, cell58, cell59,
  cell60, cell61, cell62, cell63, cell64, cell65, cell66, cell67, cell68, cell69,
  cell70, cell71, cell72, cell73, cell74, cell75, cell76, cell77, cell78, cell79,
  cell80, cell81, cell82, cell83, cell84, cell85, cell86, cell87, cell88, cell89,
  cell90, cell91, cell92, cell93, cell94, cell95, cell96, cell97, cell98, cell99,
  cell100, cell101, cell102, cell103, cell104, cell105, cell106, cell107, cell108, cell109,
  cell110, cell111, cell112, cell113, cell114, cell115, cell116, cell117, cell118, cell119,
  cell120, cell121, cell122, cell123, cell124, cell125, cell126, cell127, cell128, cell129,
  cell130, cell131, cell132, cell133, cell134, cell135, cell136, cell137, cell138, cell139,
  cell140]

private def coveredTo (hi : ℚ) : List Cell → Bool
  | [] => decide (119/500 ≤ hi)
  | c::cs => decide (c.Z.rational.lo ≤ hi) && coveredTo c.Z.rational.hi cs

private theorem cover_aux {z : ℝ} {cs : List Cell} {l : ℚ} (lo : (l:ℝ) ≤ z)
    (hi : z ≤ 119/500) (h : coveredTo l cs = true) :
    z ≤ (l:ℝ) ∨ ∃ c ∈ cs, c.Z.Contains z := by
  induction cs generalizing l with
  | nil =>
    have e := (Rat.cast_le (K := ℝ)).mpr (show 119/500 ≤ l from of_decide_eq_true h)
    push_cast at e
    exact Or.inl (hi.trans e)
  | cons c cs ih =>
    rw [coveredTo,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := (Rat.cast_le (K := ℝ)).mpr h.1
    right
    rcases le_total z (c.Z.rational.hi:ℝ) with e | e
    · exact ⟨c,List.mem_cons_self, a.trans lo,e⟩
    rcases ih e h.2 with j | ⟨d,hd,k⟩
    · exact ⟨c,List.mem_cons_self,a.trans lo,j⟩
    · exact ⟨d,List.mem_cons_of_mem _ hd,k⟩

/-- Coverage of the parameter projection only. The root obligation
is kept separate from this statement. -/
theorem covers {z : ℝ} (lo : 1709/10000 ≤ z) (hi : z ≤ 119/500) :
    ∃ c ∈ cells, c.Z.Contains z := by
  have e : coveredTo (1709/10000) cells = true := by decide +kernel
  have l : (((1709/10000 : ℚ)) : ℝ) ≤ z := by push_cast; exact lo
  rcases cover_aux l hi e with h | h
  · exact ⟨cell0,List.mem_cons_self, (Rat.cast_le.mpr
      (by decide +kernel : cell0.Z.rational.lo ≤ 1709/10000)).trans l,
      h.trans (Rat.cast_le.mpr (by decide +kernel : 1709/10000 ≤ cell0.Z.rational.hi))⟩
  · exact h

theorem checked : cells.all Cell.check = true := by
  simp only [cells,List.all_cons,List.all_nil,Bool.and_self,
    verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9,
    verified10, verified11, verified12, verified13, verified14, verified15, verified16, verified17, verified18, verified19,
    verified20, verified21, verified22, verified23, verified24, verified25, verified26, verified27, verified28, verified29,
    verified30, verified31, verified32, verified33, verified34, verified35, verified36, verified37, verified38, verified39,
    verified40, verified41, verified42, verified43, verified44, verified45, verified46, verified47, verified48, verified49,
    verified50, verified51, verified52, verified53, verified54, verified55, verified56, verified57, verified58, verified59,
    verified60, verified61, verified62, verified63, verified64, verified65, verified66, verified67, verified68, verified69,
    verified70, verified71, verified72, verified73, verified74, verified75, verified76, verified77, verified78, verified79,
    verified80, verified81, verified82, verified83, verified84, verified85, verified86, verified87, verified88, verified89,
    verified90, verified91, verified92, verified93, verified94, verified95, verified96, verified97, verified98, verified99,
    verified100, verified101, verified102, verified103, verified104, verified105, verified106, verified107, verified108, verified109,
    verified110, verified111, verified112, verified113, verified114, verified115, verified116, verified117, verified118, verified119,
    verified120, verified121, verified122, verified123, verified124, verified125, verified126, verified127, verified128, verified129,
    verified130, verified131, verified132, verified133, verified134, verified135, verified136, verified137, verified138, verified139,
    verified140]

/-- The signs and harmonic margins are checked on each whole box.
Only the third segment can vanish at the lower transition. -/
theorem upper {z p q r : ℝ} {c : Cell} (hc : c ∈ cells) (h : c.Contains z p q r)
    (root : Root z p q r) (ht : 0 ≤ third z p q r) :
    Rectifiable (candidate z p q r) ∧ EscapesAt z (candidate z p q r) ∧
      length (candidate z p q r) = ENNReal.ofReal (total z p q r) ∧
      (length (candidate z p q r)).toReal = total z p q r :=
  Cell.upper h (List.all_eq_true.mp checked c hc) root ht

end Bellman.RightPilot.Arc25.Atlas
