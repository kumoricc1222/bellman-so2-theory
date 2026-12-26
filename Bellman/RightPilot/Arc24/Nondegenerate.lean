import Bellman.RightPilot.Continue25.ContactEquality

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Arc25.Atlas
open Continue25.Contact
noncomputable section

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem checked : (Atlas.cells.all fun c =>
    decide (c.Z.rational.hi < 213/1000 ∨ 1707/8000 < c.Z.rational.lo ∨
      (c.P.hi < 0 ∧ c.Q.hi < 0 ∧ (GeoBox.byy c.Z c.P c.Q).hi < c.Q.lo))) = true := by
  decide +kernel

theorem at_contact :
    let z := Continue25.Contact.threshold
    let p := Atlas.selected z 0
    let q := Atlas.selected z 1
    let r := Atlas.selected z 2
    z ∈ Ioo (0:ℝ) (1/2) ∧ r ∈ Icc (0:ℝ) 1 ∧ Root z p q r ∧
      p < 0 ∧ q < 0 ∧ pointB z p q - pointP p q ≠ 0 := by
  let z := Continue25.Contact.threshold
  have hz : z ∈ Continue25.Contact.band :=
    Ioo_subset_Icc_self Continue25.Contact.threshold_spec.1
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have rr := Arc25.Gap.radius21 (z := z) (by linarith only [hz.1]) (by linarith only [hz.2])
  have hr : Atlas.selected z 2 ∈ Icc (0:ℝ) 1 := by
    unfold gamma25 Gap.r at rr
    constructor <;> linarith only [rr.1,rr.2]
  have hb := Atlas.selected_spec (z := z) (by linarith only [hz.1])
    (by linarith only [hz.2])
  obtain ⟨⟨c,hc,hx⟩,hroot⟩ := hb
  have hg := List.all_eq_true.mp Atlas.checked c hc
  simp only [Cell.check, Cell.basic, Bool.and_eq_true, decide_eq_true_eq] at hg
  have hd := List.all_eq_true.mp checked c hc
  simp only [decide_eq_true_eq] at hd
  have hzlo : (c.Z.rational.lo:ℝ) ≤ z := by exact hx.1.1
  have hzhi : z ≤ (c.Z.rational.hi:ℝ) := by exact hx.1.2
  have hh : c.P.hi < 0 ∧ c.Q.hi < 0 ∧ (GeoBox.byy c.Z c.P c.Q).hi < c.Q.lo := by
    rcases hd with h|h|h
    · have h' := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at h'
      exfalso
      linarith only [hzhi,h',hz.1]
    · have h' := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at h'
      exfalso
      linarith only [hzlo,h',hz.2]
    · exact h
  have hp : Atlas.selected z 0 < 0 := by
    have h' : (c.P.hi:ℝ)/(GridInterval.scale:ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hh.1) GridInterval.grid_positive
    exact (GridInterval.contains_iff.mp hx.2.1).2.trans_lt h'
  have hq : Atlas.selected z 1 < 0 := by
    have h' : (c.Q.hi:ℝ)/(GridInterval.scale:ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hh.2.1) GridInterval.grid_positive
    exact (GridInterval.contains_iff.mp hx.2.2.1).2.trans_lt h'
  have hgeom := GeoBox.geometry_sound hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hz' hr hg.1.2
  have hby : (GeoBox.byy c.Z c.P c.Q).Contains
      (pointB z (Atlas.selected z 0) (Atlas.selected z 1)).im := hgeom.2.2.2.1.2
  have hlt : ((GeoBox.byy c.Z c.P c.Q).hi:ℝ)/(GridInterval.scale:ℝ) <
      (c.Q.lo:ℝ)/(GridInterval.scale:ℝ) :=
    (div_lt_div_iff_of_pos_right GridInterval.grid_positive).mpr (by exact_mod_cast hh.2.2)
  have hby' : (pointB z (Atlas.selected z 0) (Atlas.selected z 1)).im <
      Atlas.selected z 1 :=
    (GridInterval.contains_iff.mp hby).2.trans_lt
      (hlt.trans_le (GridInterval.contains_iff.mp hx.2.2.1).1)
  refine ⟨hz',hr,hroot,hp,hq,?_⟩
  intro he
  have he' := congrArg Complex.im (sub_eq_zero.mp he)
  change (pointB z (Atlas.selected z 0) (Atlas.selected z 1)).im =
    Atlas.selected z 1 at he'
  exact (ne_of_lt hby') he'

end
end Bellman.RightPilot.Arc24
