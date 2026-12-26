import Bellman.RightPilot.Arc25.RootAtlas
import Bellman.RightPilot.Arc25.Seam0
import Bellman.RightPilot.Arc25.Seam15
import Bellman.RightPilot.Arc25.Seam30
import Bellman.RightPilot.Arc25.Seam45
import Bellman.RightPilot.Arc25.Seam60
import Bellman.RightPilot.Arc25.Seam75
import Bellman.RightPilot.Arc25.Seam90
import Bellman.RightPilot.Arc25.Seam105
import Bellman.RightPilot.Arc25.Seam120
import Bellman.RightPilot.Arc25.Seam135

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem ordered : cells.Pairwise Cell.Ordered := by
  unfold cells
  apply Cell.prepend seam0; apply Cell.prepend seam1; apply Cell.prepend seam2; apply Cell.prepend seam3; apply Cell.prepend seam4
  apply Cell.prepend seam5; apply Cell.prepend seam6; apply Cell.prepend seam7; apply Cell.prepend seam8; apply Cell.prepend seam9
  apply Cell.prepend seam10; apply Cell.prepend seam11; apply Cell.prepend seam12; apply Cell.prepend seam13; apply Cell.prepend seam14
  apply Cell.prepend seam15; apply Cell.prepend seam16; apply Cell.prepend seam17; apply Cell.prepend seam18; apply Cell.prepend seam19
  apply Cell.prepend seam20; apply Cell.prepend seam21; apply Cell.prepend seam22; apply Cell.prepend seam23; apply Cell.prepend seam24
  apply Cell.prepend seam25; apply Cell.prepend seam26; apply Cell.prepend seam27; apply Cell.prepend seam28; apply Cell.prepend seam29
  apply Cell.prepend seam30; apply Cell.prepend seam31; apply Cell.prepend seam32; apply Cell.prepend seam33; apply Cell.prepend seam34
  apply Cell.prepend seam35; apply Cell.prepend seam36; apply Cell.prepend seam37; apply Cell.prepend seam38; apply Cell.prepend seam39
  apply Cell.prepend seam40; apply Cell.prepend seam41; apply Cell.prepend seam42; apply Cell.prepend seam43; apply Cell.prepend seam44
  apply Cell.prepend seam45; apply Cell.prepend seam46; apply Cell.prepend seam47; apply Cell.prepend seam48; apply Cell.prepend seam49
  apply Cell.prepend seam50; apply Cell.prepend seam51; apply Cell.prepend seam52; apply Cell.prepend seam53; apply Cell.prepend seam54
  apply Cell.prepend seam55; apply Cell.prepend seam56; apply Cell.prepend seam57; apply Cell.prepend seam58; apply Cell.prepend seam59
  apply Cell.prepend seam60; apply Cell.prepend seam61; apply Cell.prepend seam62; apply Cell.prepend seam63; apply Cell.prepend seam64
  apply Cell.prepend seam65; apply Cell.prepend seam66; apply Cell.prepend seam67; apply Cell.prepend seam68; apply Cell.prepend seam69
  apply Cell.prepend seam70; apply Cell.prepend seam71; apply Cell.prepend seam72; apply Cell.prepend seam73; apply Cell.prepend seam74
  apply Cell.prepend seam75; apply Cell.prepend seam76; apply Cell.prepend seam77; apply Cell.prepend seam78; apply Cell.prepend seam79
  apply Cell.prepend seam80; apply Cell.prepend seam81; apply Cell.prepend seam82; apply Cell.prepend seam83; apply Cell.prepend seam84
  apply Cell.prepend seam85; apply Cell.prepend seam86; apply Cell.prepend seam87; apply Cell.prepend seam88; apply Cell.prepend seam89
  apply Cell.prepend seam90; apply Cell.prepend seam91; apply Cell.prepend seam92; apply Cell.prepend seam93; apply Cell.prepend seam94
  apply Cell.prepend seam95; apply Cell.prepend seam96; apply Cell.prepend seam97; apply Cell.prepend seam98; apply Cell.prepend seam99
  apply Cell.prepend seam100; apply Cell.prepend seam101; apply Cell.prepend seam102; apply Cell.prepend seam103; apply Cell.prepend seam104
  apply Cell.prepend seam105; apply Cell.prepend seam106; apply Cell.prepend seam107; apply Cell.prepend seam108; apply Cell.prepend seam109
  apply Cell.prepend seam110; apply Cell.prepend seam111; apply Cell.prepend seam112; apply Cell.prepend seam113; apply Cell.prepend seam114
  apply Cell.prepend seam115; apply Cell.prepend seam116; apply Cell.prepend seam117; apply Cell.prepend seam118; apply Cell.prepend seam119
  apply Cell.prepend seam120; apply Cell.prepend seam121; apply Cell.prepend seam122; apply Cell.prepend seam123; apply Cell.prepend seam124
  apply Cell.prepend seam125; apply Cell.prepend seam126; apply Cell.prepend seam127; apply Cell.prepend seam128; apply Cell.prepend seam129
  apply Cell.prepend seam130; apply Cell.prepend seam131; apply Cell.prepend seam132; apply Cell.prepend seam133; apply Cell.prepend seam134
  apply Cell.prepend seam135; apply Cell.prepend seam136; apply Cell.prepend seam137; apply Cell.prepend seam138; apply Cell.prepend seam139
  simp

/-- Roots are unique in the union of the specified fibres, including
both descriptions of every shared endpoint. -/
theorem branch_unique {z : ℝ} {x y : Vec} (hx : Branch z x) (hy : Branch z y) :
    x = y := by
  obtain ⟨⟨a,ha,hx⟩,rx⟩ := hx
  obtain ⟨⟨b,hb,hy⟩,ry⟩ := hy
  exact Cell.matches_all ordered unique_in_cell a ha b hb hx rx hy ry

theorem branch_existsUnique {z : ℝ} (lo : 1709/10000 ≤ z) (hi : z ≤ 119/500) :
    ∃! x, Branch z x := by
  obtain ⟨x,hx⟩ := branch_exists lo hi
  exact ⟨x,hx,fun _ hy => branch_unique hy hx⟩

/-- Outside the union of the certified parameter intervals the fallback
value carries no mathematical assertion. -/
noncomputable def selected (z : ℝ) : Vec := by
  classical
  exact if h : ∃ x, Branch z x then Classical.choose h else 0

theorem selected_eq {z : ℝ} {x : Vec} (hx : Branch z x) : selected z = x := by
  have h : ∃ y, Branch z y := ⟨x,hx⟩
  rw [selected, dif_pos h]
  exact branch_unique (Classical.choose_spec h) hx

theorem selected_mem {c : Cell} (hc : c ∈ cells) {z : ℝ} (hz : c.Z.Contains z) :
    c.Contains z (selected z 0) (selected z 1) (selected z 2) ∧
    Root z (selected z 0) (selected z 1) (selected z 2) := by
  obtain ⟨x,⟨hx,rx⟩,_⟩ := unique_in_cell c hc z hz
  have e : selected z = x := selected_eq ⟨⟨c,hc,hx⟩,rx⟩
  rw [e]
  exact ⟨hx,rx⟩

theorem selected_spec {z : ℝ} (lo : 1709/10000 ≤ z) (hi : z ≤ 119/500) :
    Branch z (selected z) := by
  obtain ⟨x,hx⟩ := branch_exists lo hi
  rwa [selected_eq hx]

noncomputable def arcPath (z : ℝ) := candidate z (selected z 0) (selected z 1) (selected z 2)
noncomputable def arcLength (z : ℝ) := total z (selected z 0) (selected z 1) (selected z 2)

theorem selected_upper {z : ℝ} (lo : 87/500 ≤ z) (hi : z ≤ 119/500) :
    Rectifiable (arcPath z) ∧ EscapesAt z (arcPath z) ∧
      length (arcPath z) = ENNReal.ofReal (arcLength z) ∧
      (length (arcPath z)).toReal = arcLength z :=
  branch_upper (selected_spec (by linarith only [lo]) hi) lo

end Bellman.RightPilot.Arc25.Atlas
