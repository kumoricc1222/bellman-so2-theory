import Bellman.RightPilot.Arc25.Roots0
import Bellman.RightPilot.Arc25.Roots15
import Bellman.RightPilot.Arc25.Roots30
import Bellman.RightPilot.Arc25.Roots45
import Bellman.RightPilot.Arc25.Roots60
import Bellman.RightPilot.Arc25.Roots75
import Bellman.RightPilot.Arc25.Roots90
import Bellman.RightPilot.Arc25.Roots105
import Bellman.RightPilot.Arc25.Roots120
import Bellman.RightPilot.Arc25.Roots135
import Bellman.RightPilot.Arc25.Positive

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private theorem step {a : Cell} {l : List Cell} (h : a.UniqueRoot)
    (hs : ∀ b ∈ l, Cell.UniqueRoot b) : ∀ b ∈ a :: l, Cell.UniqueRoot b :=
  List.forall_mem_cons.mpr ⟨h,hs⟩

/-- The three contact and stationarity equations determine a unique
point in each listed fibre. -/
theorem unique_in_cell : ∀ c ∈ cells, Cell.UniqueRoot c := by
  unfold cells
  apply step root0; apply step root1; apply step root2; apply step root3; apply step root4; apply step root5; apply step root6; apply step root7; apply step root8; apply step root9
  apply step root10; apply step root11; apply step root12; apply step root13; apply step root14; apply step root15; apply step root16; apply step root17; apply step root18; apply step root19
  apply step root20; apply step root21; apply step root22; apply step root23; apply step root24; apply step root25; apply step root26; apply step root27; apply step root28; apply step root29
  apply step root30; apply step root31; apply step root32; apply step root33; apply step root34; apply step root35; apply step root36; apply step root37; apply step root38; apply step root39
  apply step root40; apply step root41; apply step root42; apply step root43; apply step root44; apply step root45; apply step root46; apply step root47; apply step root48; apply step root49
  apply step root50; apply step root51; apply step root52; apply step root53; apply step root54; apply step root55; apply step root56; apply step root57; apply step root58; apply step root59
  apply step root60; apply step root61; apply step root62; apply step root63; apply step root64; apply step root65; apply step root66; apply step root67; apply step root68; apply step root69
  apply step root70; apply step root71; apply step root72; apply step root73; apply step root74; apply step root75; apply step root76; apply step root77; apply step root78; apply step root79
  apply step root80; apply step root81; apply step root82; apply step root83; apply step root84; apply step root85; apply step root86; apply step root87; apply step root88; apply step root89
  apply step root90; apply step root91; apply step root92; apply step root93; apply step root94; apply step root95; apply step root96; apply step root97; apply step root98; apply step root99
  apply step root100; apply step root101; apply step root102; apply step root103; apply step root104; apply step root105; apply step root106; apply step root107; apply step root108; apply step root109
  apply step root110; apply step root111; apply step root112; apply step root113; apply step root114; apply step root115; apply step root116; apply step root117; apply step root118; apply step root119
  apply step root120; apply step root121; apply step root122; apply step root123; apply step root124; apply step root125; apply step root126; apply step root127; apply step root128; apply step root129
  apply step root130; apply step root131; apply step root132; apply step root133; apply step root134; apply step root135; apply step root136; apply step root137; apply step root138; apply step root139
  apply step root140
  simp

def Branch (z : ℝ) (x : Vec) : Prop :=
  (∃ c ∈ cells, c.Contains z (x 0) (x 1) (x 2)) ∧ Root z (x 0) (x 1) (x 2)

theorem branch_exists {z : ℝ} (lo : 1709/10000 ≤ z) (hi : z ≤ 119/500) :
    ∃ x, Branch z x := by
  obtain ⟨c,hc,hz⟩ := covers lo hi
  obtain ⟨x,⟨hx,hr⟩,_⟩ := unique_in_cell c hc z hz
  exact ⟨x,⟨c,hc,hx⟩,hr⟩

theorem branch_upper {z : ℝ} {x : Vec} (hx : Branch z x) (hz : 87/500 ≤ z) :
    Rectifiable (candidate z (x 0) (x 1) (x 2)) ∧
    EscapesAt z (candidate z (x 0) (x 1) (x 2)) ∧
    length (candidate z (x 0) (x 1) (x 2)) = ENNReal.ofReal (total z (x 0) (x 1) (x 2)) ∧
    (length (candidate z (x 0) (x 1) (x 2))).toReal = total z (x 0) (x 1) (x 2) := by
  obtain ⟨⟨c,hc,h⟩,hr⟩ := hx
  exact upper hc h hr (third_positive hc h hz)

theorem feasible_arc {z : ℝ} (lo : 87/500 ≤ z) (hi : z ≤ 119/500) :
    ∃ x, Branch z x ∧ Rectifiable (candidate z (x 0) (x 1) (x 2)) ∧
      EscapesAt z (candidate z (x 0) (x 1) (x 2)) ∧
      length (candidate z (x 0) (x 1) (x 2)) = ENNReal.ofReal (total z (x 0) (x 1) (x 2)) ∧
      (length (candidate z (x 0) (x 1) (x 2))).toReal = total z (x 0) (x 1) (x 2) := by
  obtain ⟨x,hx⟩ := branch_exists (by linarith only [lo]) hi
  exact ⟨x,hx,branch_upper hx lo⟩

end Bellman.RightPilot.Arc25.Atlas
