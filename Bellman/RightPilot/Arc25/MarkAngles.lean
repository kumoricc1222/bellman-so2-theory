import Bellman.RightPilot.Arc25.Window21
import Bellman.RightPilot.Arc25.PrefixSum
import Bellman.RightPilot.RefinedAngles
import Bellman.RightPilot.RefinedOrder

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- Positions in the angular order of the refined 25-label forest. -/
def keptIndex : Fin 22 → Fin 25 :=
  ![0,1,2,3,4,6,7,8,9,10,11,12,14,15,16,17,18,20,21,22,23,24]

theorem keptIndex_sorted : StrictMono keptIndex := by decide +kernel

/-- The historical cyclic labels refer to these positions of the original
forest, with precisely the three unmarked positions removed. -/
theorem keptIndex_labels (i : Fin 22) :
    Refined.rank (Refined.atPos (keptIndex i)) = keptIndex i := by
  have h : ∀ j : Fin 25, Refined.rank (Refined.atPos j) = j := by decide +kernel
  exact h _

def markAngle (z : ℝ) (i : Fin 22) := Refined.turn (S28.theta z) (keptIndex i)

def movingAngle (z : ℝ) (j : Fin 3) (δ : ℝ) :=
  (![0,Real.pi/2,3*Real.pi/2-S28.theta z] j : ℝ) + δ

theorem markAngle_sorted {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    StrictMono (markAngle z) :=
  (Refined.turn_sorted (by linarith only [lo] : 1/5 ≤ z)
    (by linarith only [hi] : z ≤ 1/4)).comp keptIndex_sorted

@[simp] theorem markAngle_first (z : ℝ) : markAngle z 0 = 0 := rfl
@[simp] theorem markAngle_last (z : ℝ) : markAngle z 21 = 2*Real.pi := rfl

def gapLeft (d : Fin 2) (j : Fin 3) : Fin 22 :=
  ⟨gapPos d j - 1, by fin_cases d <;> fin_cases j <;> decide⟩

def gapRight (d : Fin 2) (j : Fin 3) : Fin 22 :=
  ⟨gapPos d j, by fin_cases d <;> fin_cases j <;> decide⟩

private theorem theta_lower {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    (44/100:ℝ) < S28.theta z := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb : (44/100:ℝ) < legB z := by
    nlinarith only [legB_sq hz.1.le,legB_pos hz.1,lo]
  exact hb.trans_le ((S28.theta_sin hz).symm.le.trans (Real.sin_le (S28.theta_mem hz).1.le))

/-- Every angle in the indicated subwindow is strictly between its two
adjacent historical marks. -/
theorem movingAngle_between {z δ : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (d : Fin 2) (j : Fin 3) (hd : δ ∈ Ioo (starts z d) (ends z d)) :
    markAngle z (gapLeft d j) < movingAngle z j δ ∧
      movingAngle z j δ < markAngle z (gapRight d j) := by
  have hw : 0 ≤ s z ∧ s z < gamma25 ∧ gamma25 < r z := window21 lo hi
  have hr : r z ≤ 17/100 := (radius21 lo hi).2
  have ht := theta_lower lo hi
  fin_cases d
  · change s z < δ ∧ δ < gamma25 at hd
    fin_cases j
    · change 0 < 0 + δ ∧ 0 + δ < 7/100
      unfold gamma25 at hd
      constructor <;> linarith only [hd.1,hd.2,hw.1]
    · change Real.pi/2 < Real.pi/2 + δ ∧ Real.pi/2 + δ < Real.pi/2+7/100
      unfold gamma25 at hd
      constructor <;> linarith only [hd.1,hd.2,hw.1]
    · change 3*Real.pi/2-S28.theta z < (3*Real.pi/2-S28.theta z)+δ ∧
        (3*Real.pi/2-S28.theta z)+δ < (3*Real.pi/2-S28.theta z)+7/100
      unfold gamma25 at hd
      constructor <;> linarith only [hd.1,hd.2,hw.1]
  · change gamma25 < δ ∧ δ < r z at hd
    unfold gamma25 at hd
    fin_cases j
    · change 7/100 < 0 + δ ∧ 0 + δ < S28.theta z-Real.pi/12
      constructor <;> linarith only [hd.1,hd.2,hr,ht,Real.pi_lt_d2]
    · change Real.pi/2+7/100 < Real.pi/2+δ ∧
        Real.pi/2+δ < S28.theta z-Real.pi/12+Real.pi/2
      constructor <;> linarith only [hd.1,hd.2,hr,ht,Real.pi_lt_d2]
    · change 3*Real.pi/2-S28.theta z+7/100 < (3*Real.pi/2-S28.theta z)+δ ∧
        (3*Real.pi/2-S28.theta z)+δ < 3*Real.pi/2
      constructor <;> linarith only [hd.1,hd.2,hr,ht]

theorem phase_between {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (k : ℕ) (d : Fin 2) (n : Fin (k+1)) (j : Fin 3) :
    markAngle z (gapLeft d j) < movingAngle z j (phase z k d n) ∧
      movingAngle z j (phase z k d n) < markAngle z (gapRight d j) :=
  movingAngle_between lo hi d j (meshMidpoint_mem (by
    have hw : 0 ≤ s z ∧ s z < gamma25 ∧ gamma25 < r z := window21 lo hi
    fin_cases d
    · exact hw.2.1
    · exact hw.2.2) k n)

theorem movingAngle_phase_sorted {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (k : ℕ) (d : Fin 2) (j : Fin 3) :
    StrictMono (fun n : Fin (k+1) => movingAngle z j (phase z k d n)) := by
  have hw : s z < gamma25 ∧ gamma25 < r z := (window21 lo hi).2
  have hp : starts z d < ends z d := by
    fin_cases d
    · exact hw.1
    · exact hw.2
  intro n m hnm
  have hn : (n.val:ℝ) < m.val := by exact_mod_cast hnm
  have hpos : 0 < (ends z d - starts z d)/((k:ℝ)+1) :=
    div_pos (sub_pos.mpr hp) (by positivity)
  have hh := mul_lt_mul_of_pos_right hn hpos
  unfold movingAngle phase meshMidpoint meshAngle
  push_cast
  linarith only [hh]

end
end Bellman.RightPilot.Arc25.Gap
