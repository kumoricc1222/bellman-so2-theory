import Bellman.RightPilot.Arc25.ThirdExpression
import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Arc25.Roots0

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def thirdLeft : Cell :=
  ⟨⟨17090000000000,17090000000000⟩, ⟨-73890090413815,-73890088413815⟩,
    ⟨-23244149773992,-23244147773992⟩, ⟨25023816198972,25023818198972⟩⟩

def thirdRight : Cell :=
  ⟨⟨17100000000000,17100000000000⟩, ⟨-73887167719587,-73887165719587⟩,
    ⟨-23245924309151,-23245922309151⟩, ⟨25001077497510,25001079497510⟩⟩

theorem thirdLeftRoot : thirdLeft.UniqueRoot :=
  Cell.rootCheck_sound (Q := pre0) (by decide +kernel)

theorem thirdRightRoot : thirdRight.UniqueRoot :=
  Cell.rootCheck_sound (Q := pre0) (by decide +kernel)

private def inside (a b : GridInterval) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
private instance (a b : GridInterval) : Decidable (inside a b) := by unfold inside; infer_instance

private theorem inside_mem {a b : GridInterval} (h : inside a b) {x : ℝ}
    (hx : a.Contains x) : b.Contains x := by
  rw [GridInterval.contains_iff] at hx ⊢
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) GridInterval.grid_positive.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2) GridInterval.grid_positive.le)⟩

private theorem selected_point {c : Cell} {z : ℝ} (hu : c.UniqueRoot) (hz : c.Z.Contains z)
    (hn : inside c.Z cell0.Z ∧ inside c.P cell0.P ∧ inside c.Q cell0.Q ∧ inside c.R cell0.R) :
    c.Contains z (selected z 0) (selected z 1) (selected z 2) := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := hu z hz
  have hp : cell0.Contains z (x 0) (x 1) (x 2) :=
    ⟨inside_mem hn.1 hx.1,inside_mem hn.2.1 hx.2.1,
      inside_mem hn.2.2.1 hx.2.2.1,inside_mem hn.2.2.2 hx.2.2.2⟩
  have hc : cell0 ∈ cells := by simp [cells]
  have he : selected z = x := selected_eq ⟨⟨cell0,hc,hp⟩,hr⟩
  rw [he]
  exact hx

private def thirdEnclose (c : Cell) := do
  let t ← thirdForm.run (fun i => SlopeBox.const (ι := Fin 1) (![c.Z,c.P,c.Q,c.R] i))
  return t.val

private theorem third_mem {c : Cell} {z p q r : ℝ} (h : c.Contains z p q r)
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) {J : GridInterval}
    (hj : thirdEnclose c = some J) : J.Contains (third z p q r) := by
  simp only [thirdEnclose,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hj
  obtain ⟨t,ht,rfl⟩ := hj
  have hv : ∀ i : Fin 4, (SlopeBox.const (ι := Fin 1) (![c.Z,c.P,c.Q,c.R] i)).Encloses
      0 0 (![z,p,q,r] i) (![z,p,q,r] i) := by
    intro i
    fin_cases i
    · exact SlopeBox.const_sound _ h.1
    · exact SlopeBox.const_sound _ h.2.1
    · exact SlopeBox.const_sound _ h.2.2.1
    · exact SlopeBox.const_sound _ h.2.2.2
  rw [← thirdForm_eval hz hr]
  exact (Formula.sound hv ht).1

theorem third_left_negative : third (1709/10000) (selected (1709/10000) 0)
    (selected (1709/10000) 1) (selected (1709/10000) 2) < 0 := by
  have hz : thirdLeft.Z.Contains (1709/10000 : ℝ) := by
    rw [GridInterval.contains_iff]; norm_num [thirdLeft,GridInterval.scale]
  have hx := selected_point thirdLeftRoot hz (by decide +kernel)
  have hr : selected (1709/10000) 2 ∈ Icc (0:ℝ) 1 :=
    ((by decide +kernel : thirdLeft.admissible).range hz ((Cell.domain_coords hz).mpr hx)).2
  have hp : (thirdEnclose thirdLeft).any (fun j => decide (j.rational.hi < 0)) = true := by
    decide +kernel
  cases hj : thirdEnclose thirdLeft with
  | none => simp [hj] at hp
  | some j =>
    simp only [hj,Option.any_some,decide_eq_true_eq] at hp
    have ht := (Rat.cast_lt (K := ℝ)).mpr hp
    push_cast at ht
    exact (third_mem hx (by norm_num) hr hj).2.trans_lt ht

theorem third_right_positive : 0 < third (171/1000) (selected (171/1000) 0)
    (selected (171/1000) 1) (selected (171/1000) 2) := by
  have hz : thirdRight.Z.Contains (171/1000 : ℝ) := by
    rw [GridInterval.contains_iff]; norm_num [thirdRight,GridInterval.scale]
  have hx := selected_point thirdRightRoot hz (by decide +kernel)
  have hr : selected (171/1000) 2 ∈ Icc (0:ℝ) 1 :=
    ((by decide +kernel : thirdRight.admissible).range hz ((Cell.domain_coords hz).mpr hx)).2
  have hp : (thirdEnclose thirdRight).any (fun j => decide (0 < j.rational.lo)) = true := by
    decide +kernel
  cases hj : thirdEnclose thirdRight with
  | none => simp [hj] at hp
  | some j =>
    simp only [hj,Option.any_some,decide_eq_true_eq] at hp
    have ht := (Rat.cast_lt (K := ℝ)).mpr hp
    push_cast at ht
    exact ht.trans_le (third_mem hx (by norm_num) hr hj).1

end Bellman.RightPilot.Arc25.Atlas
