import Bellman.RightPilot.Arc25.MarginCheck
import Bellman.RightPilot.Arc25.GeometryBox
import Bellman.RightPilot.Arc25.Upper

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc25

structure Cell where
  Z : GridInterval
  P : GridInterval
  Q : GridInterval
  R : GridInterval

def Cell.Contains (c : Cell) (z p q r : ℝ) : Prop :=
  c.Z.Contains z ∧ c.P.Contains p ∧ c.Q.Contains q ∧ c.R.Contains r

def Cell.geometry (c : Cell) := GeoBox.geometry c.Z c.P c.Q c.R

def Cell.basic (c : Cell) : Bool :=
  decide (0 < c.Z.rational.lo ∧ c.Z.rational.hi < 1/2 ∧
    0 ≤ c.R.rational.lo ∧ c.R.rational.hi ≤ 1) &&
  GeoBox.geometryCheck c.Z c.P c.Q c.R

def Geo.valid (g : Geo) : Bool := g.check && decide (0 ≤ g.fourth.lo)

def Cell.check (c : Cell) : Bool := c.basic && c.geometry.valid

theorem Cell.upper {c : Cell} {z p q r : ℝ} (h : c.Contains z p q r) (hc : c.check = true)
    (root : Root z p q r) (ht : 0 ≤ third z p q r) :
    Rectifiable (candidate z p q r) ∧ EscapesAt z (candidate z p q r) ∧
      length (candidate z p q r) = ENNReal.ofReal (total z p q r) ∧
      (length (candidate z p q r)).toReal = total z p q r := by
  obtain ⟨hZ,hP,hQ,hR⟩ := h
  simp only [Cell.check,Cell.basic,Geo.valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨a,b,d,e⟩,hg⟩,m,l⟩ := hc
  have ha := (Rat.cast_lt (K := ℝ)).mpr a
  have hb := (Rat.cast_lt (K := ℝ)).mpr b
  have hd := (Rat.cast_le (K := ℝ)).mpr d
  have he := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at ha hb hd he
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨ha.trans_le hZ.1,hZ.2.trans_lt hb⟩
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hd.trans hR.1,hR.2.trans he⟩
  have f := GeoBox.geometry_sound hZ hP hQ hR hz hr hg
  have k := coordinates_contacts hz hr root.contact
  have v : c.geometry.fourth.Contains (fourth z p q r) := f.2.2.2.2.2.2.2.2.2
  have h₄ := (GridInterval.contains_iff.mp v).1
  have hl : 0 ≤ (c.geometry.fourth.lo : ℝ) := by exact_mod_cast l
  exact candidate_upper hz hr root ht
    ((div_nonneg hl GridInterval.grid_positive.le).trans h₄)
    (Geo.sound (by linarith only [hz.2]) hr.1 k f m)

end Bellman.RightPilot.Arc25
