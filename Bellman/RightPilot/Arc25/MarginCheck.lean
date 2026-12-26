import Bellman.RightPilot.Arc25.Geo
import Bellman.RightPilot.Arc25.Tangent

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Geo

def O : ComplexInterval := ComplexInterval.ofReal (GridInterval.point 0)

def angle (t : ℚ) : ComplexInterval :=
  let u := ComplexInterval.atAngle (t/4)
  let v := u.mul u
  v.mul v

theorem angle_sound {t : ℚ} (ht : |t/4| ≤ 1) : (angle t).Contains (cis t) := by
  have i := ComplexInterval.atAngle_sound ht
  have j := ComplexInterval.mul_sound i i
  have k := ComplexInterval.mul_sound j j
  rw [← cis_add,← cis_add] at k
  push_cast at k
  rw [show (t:ℝ)/4+(t:ℝ)/4+((t:ℝ)/4+(t:ℝ)/4) = (t:ℝ) by ring] at k
  exact k

def test (G : Geo) (t : ℚ) (X Y H : ComplexInterval) : Bool :=
  let U := X.sub H
  let V := Y.sub H
  let i := (G.b.mul U.re).sub (G.a.mul V.im)
  let j := (G.b.neg.mul U.im).sub (G.a.mul V.re)
  let w := angle t
  decide (1 ≤ ((i.mul w.re).add (j.mul w.im)).rational.lo)

theorem test_sound {G : Geo} {z : ℝ} (ha : G.a.Contains (legA z)) (hb : G.b.Contains (legB z))
    {t : ℚ} {X Y H : ComplexInterval} {x y h : ℂ} (hx : X.Contains x)
    (hy : Y.Contains y) (hh : H.Contains h) (ht : |t/4| ≤ 1)
    (hc : G.test t X Y H = true) : 1 ≤ score z t x y h := by
  have i := ComplexInterval.sub_sound hx hh
  have j := ComplexInterval.sub_sound hy hh
  have d := angle_sound ht
  have e := GridInterval.add_sound
    (GridInterval.mul_sound (GridInterval.sub_sound
      (GridInterval.mul_sound hb i.1) (GridInterval.mul_sound ha j.2)) d.1)
    (GridInterval.mul_sound (GridInterval.sub_sound
      (GridInterval.mul_sound (GridInterval.neg_sound hb) i.2)
      (GridInterval.mul_sound ha j.1)) d.2)
  rw [cis_re,cis_im] at e
  rw [score_harmonic]
  apply le_trans _ e.1
  exact_mod_cast of_decide_eq_true hc

def leftExit (G : Geo) : GridInterval :=
  (((G.b.mul G.P.re).sub (G.a.mul G.P.im)).mul G.cr).sub
    (((G.b.mul G.P.im).add (G.a.mul G.P.re)).mul G.sr)

def exitCheck (G : Geo) : Bool :=
  decide (0 ≤ G.leftExit.rational.lo) ||
  (decide (G.r.rational.hi ≤ 13/50 ∧
      13/50-G.r.rational.lo ≤ (19/10)*(G.a.mul G.third).rational.lo) &&
    G.test (13/50) G.D G.B O)

def check (G : Geo) : Bool :=
  G.test (-21/20) O G.D G.B && G.test (-21/20) O G.D G.P &&
  G.test (-21/100) O G.D G.P && G.test (-21/100) G.D G.D G.P &&
  G.exitCheck && G.test (7/5) G.D G.B O && G.test (7/5) G.B G.P O &&
  G.test (74/25) G.B G.P G.D && G.test (74/25) G.P O G.D &&
  G.test (39/10) G.P O G.D && G.test (39/10) O O G.B

private theorem zero : O.Contains 0 := by
  simpa using ComplexInterval.ofReal_sound (GridInterval.point_sound 0)

variable {z r s ρ fourth : ℝ} {P B C D : ℂ} {G : Geo}

theorem exit_sound (hz : z < 1) (hr : 0 ≤ r) (c : Contacts z P B C D ρ r s)
    (h : G.Contains z P B D r (dot (u r) (C-B)) fourth) (v : G.exitCheck = true) :
    1 ≤ score z r D B 0 ∨ (1 ≤ score z (13/50) D B P ∧ 1 ≤ score z (13/50) D B 0) := by
  obtain ⟨a,b,p,b',d,r',cr,sr,t,_⟩ := h
  rcases Bool.or_eq_true_iff.mp v with f | f
  · left
    apply exit_left hz c
    have e := GridInterval.sub_sound
      (GridInterval.mul_sound (GridInterval.sub_sound
        (GridInterval.mul_sound b p.1) (GridInterval.mul_sound a p.2)) cr)
      (GridInterval.mul_sound (GridInterval.add_sound
        (GridInterval.mul_sound b p.2) (GridInterval.mul_sound a p.1)) sr)
    apply le_trans _ e.1
    have g : 0 ≤ G.leftExit.rational.lo := of_decide_eq_true f
    exact_mod_cast g
  · right
    obtain ⟨j,k⟩ := Bool.and_eq_true_iff.mp f
    have l : G.r.rational.hi ≤ 13/50 ∧
        13/50-G.r.rational.lo ≤ (19/10)*(G.a.mul G.third).rational.lo := of_decide_eq_true j
    have e := (Rat.cast_le (K := ℝ)).mpr l.1
    have g := (Rat.cast_le (K := ℝ)).mpr l.2
    push_cast at e g
    refine ⟨exit_right hz c ⟨hr,r'.2.trans e⟩ ?_,?_⟩
    · linarith only [g,r'.1,(GridInterval.mul_sound a t).1]
    · have f := test_sound a b d b' zero (t := 13/50) (by rw [abs_le]; norm_num) k
      push_cast at f
      exact f

theorem sound (hz : z < 1) (hr : 0 ≤ r) (c : Contacts z P B C D ρ r s)
    (h : G.Contains z P B D r (dot (u r) (C-B)) fourth)
    (v : G.check = true) : Margins z P B D r := by
  simp only [check,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩,v7⟩,v8⟩,v9⟩,v10⟩,v11⟩ := v
  have exit := exit_sound hz hr c h v5
  obtain ⟨a,b,p,k,d,_⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,exit,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have f := test_sound a b zero d k (t := -21/20) (by rw [abs_le]; norm_num) v1
    push_cast at f
    exact f
  · have f := test_sound a b zero d p (t := -21/20) (by rw [abs_le]; norm_num) v2
    push_cast at f
    exact f
  · have f := test_sound a b zero d p (t := -21/100) (by rw [abs_le]; norm_num) v3
    push_cast at f
    exact f
  · have f := test_sound a b d d p (t := -21/100) (by rw [abs_le]; norm_num) v4
    push_cast at f
    exact f
  · have f := test_sound a b d k zero (t := 7/5) (by rw [abs_le]; norm_num) v6
    push_cast at f
    exact f
  · have f := test_sound a b k p zero (t := 7/5) (by rw [abs_le]; norm_num) v7
    push_cast at f
    exact f
  · have f := test_sound a b k p d (t := 74/25) (by rw [abs_le]; norm_num) v8
    push_cast at f
    exact f
  · have f := test_sound a b p zero d (t := 74/25) (by rw [abs_le]; norm_num) v9
    push_cast at f
    exact f
  · have f := test_sound a b p zero d (t := 39/10) (by rw [abs_le]; norm_num) v10
    push_cast at f
    exact f
  · have f := test_sound a b zero zero k (t := 39/10) (by rw [abs_le]; norm_num) v11
    push_cast at f
    exact f

end Bellman.RightPilot.Arc25.Geo
