import Bellman.RightPilot.Arc24.Centered
import Bellman.RightPilot.Arc24.Coordinates
import Bellman.RightPilot.Arc24.Score
import Bellman.RightPilot.Arc24.Harmonic

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Angular
open Arc25 Coordinates

def o : Formula × Formula := (.lit 0,.lit 0)
def p := (px,py)
def q := (qx,qy)
def b := (bx,byCoord)
def d : Formula × Formula := (.lit 0,dy)

/-- Two witnesses at each of the six cuts, in the order of Margins. -/
def tests : List Formula :=
  [Score.term (-21/20) o d b,
   Score.term (-21/20) o d p,
   Score.term (-21/100) o d p,
   Score.term (-21/100) d d p,
   Score.term (13/50) d b p,
   Score.term (13/50) d b o,
   Score.term (7/5) d b o,
   Score.term (7/5) b q o,
   Score.term (74/25) b q d,
   Score.term (74/25) q o d,
   Score.term (39/10) q o d,
   Score.term (39/10) o o b]

def cells := Left.cells ++ Segments.cells

def good (c : Cell) (f : Formula) : Bool :=
  match Centered.bound c f with
  | none => false
  | some J => decide (1 ≤ J.rational.lo)

def check (c : Cell) := tests.all (good c)

theorem cover {z : ℝ} (hz : z ∈ Joined.interval) :
    ∃ c ∈ cells, c.Z.Contains z ∧ Joined.selected z ∈ c.domain := by
  rcases le_total z (21/100) with h|h
  · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
    obtain ⟨c,hc,ht,hm⟩ := Left.cover hl
    rw [Joined.of_left hl]
    exact ⟨c,List.mem_append_left _ hc,ht,hm⟩
  · have hr : z ∈ Band.interval := ⟨h,hz.2⟩
    obtain ⟨c,hc,ht,hm⟩ := Segments.cover hr
    rw [Joined.of_right hr]
    exact ⟨c,List.mem_append_right _ hc,ht,hm⟩

theorem good_sound {c : Cell} {f : Formula} {z : ℝ} (ht : c.Z.Contains z)
    (hm : Joined.selected z ∈ c.domain) (hp : good c f = true) :
    1 ≤ f.eval ![z,Joined.χ z,Joined.r z,0] := by
  have hx := (Cell.domain_coords ht).mp hm
  unfold good at hp
  cases he : Centered.bound c f with
  | none => simp [he] at hp
  | some J =>
    have h : 1 ≤ J.rational.lo := by simpa [he] using hp
    have v := Centered.bound_sound he ht hx.2.1 hx.2.2.1
    apply le_trans _ v.1
    exact_mod_cast h

private def represents (z : ℝ) (X : Formula × Formula) (x : ℂ) : Prop :=
  X.1.eval ![z,Joined.χ z,Joined.r z,0] = x.re ∧
  X.2.eval ![z,Joined.χ z,Joined.r z,0] = x.im

set_option maxHeartbeats 2000000 in
theorem sound {z : ℝ} (hz : z ∈ Joined.interval) (cert : cells.all check = true) :
    Margins z (Joined.P z) (Joined.Q z) (Joined.B z) (Joined.D z) := by
  obtain ⟨c,hc,ht,hm⟩ := cover hz
  have all := List.all_eq_true.mp cert c hc
  simp only [check,tests,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at all
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := all
  obtain ⟨xp,yp,xq,yq,xb,yb,yd⟩ := Coordinates.values hz
  have ho : represents z o 0 := by norm_num [represents,o,Formula.eval]
  have hp : represents z p (Joined.P z) := ⟨xp,yp⟩
  have hq : represents z q (Joined.Q z) := ⟨xq,yq⟩
  have hb : represents z b (Joined.B z) := ⟨xb,yb⟩
  have hd : represents z d (Joined.D z) := ⟨by norm_num [d, Formula.eval, Joined.D],yd⟩
  have atCut {t : ℚ} {X Y H : Formula × Formula} {x y h : ℂ}
      (hx : represents z X x) (hy : represents z Y y) (hh : represents z H h)
      (ha : good c (Score.term t X Y H) = true) : 1 ≤ score z (t:ℝ) x y h := by
    rw [← Score.term_eval t z (Joined.χ z) (Joined.r z) X Y H x y h
      hx.1 hx.2 hy.1 hy.2 hh.1 hh.2]
    exact good_sound ht hm ha
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut ho hd hb a0
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut ho hd hp a1
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut ho hd hp a2
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hd hd hp a3
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hd hb hp a4
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hd hb ho a5
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hd hb ho a6
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hb hq ho a7
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hb hq hd a8
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hq ho hd a9
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut hq ho hd a10
  · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using atCut ho ho hb a11

end Bellman.RightPilot.Arc24.Angular
