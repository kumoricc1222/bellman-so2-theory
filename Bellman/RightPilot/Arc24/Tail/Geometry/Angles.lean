import Bellman.RightPilot.Arc24.Tail.Geometry.Visits
import Bellman.RightPilot.Arc25.BoundaryVisits

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Arc25.Gap Continue25.Contact
noncomputable section

private theorem high {z : ℝ} (hi : z ≤ threshold) : z ≤ 119/500 := by
  linarith only [hi,threshold_spec.1.2]

private theorem theta_lower_left {z : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ 119/500) :
    (44/100:ℝ) < S28.theta z := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb : (44/100:ℝ) < legB z := by
    nlinarith only [legB_sq hz.1.le,legB_pos hz.1,lo]
  exact hb.trans_le ((S28.theta_sin hz).symm.le.trans (Real.sin_le (S28.theta_mem hz).1.le))

private theorem radius_upper {z : ℝ} (hz : z ∈ Joined.interval) : Joined.r z ≤ 172/1000 := by
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
    rw [Joined.r,Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Left.spec hl).1) 1
    change Left.cell.Q.Contains (Left.selected z 1) at hh
    have hh' := GridInterval.contains_iff.mp hh
    norm_num [Left.cell,GridInterval.scale] at hh'
    linarith only [hh'.2]
  · have hb : z ∈ Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Joined.r,Joined.of_right hb]
    have hh := (Band.domain.mp (Band.spec hb).1).2.1
    linarith only [hh.2]

theorem movingAngle_between {z δ : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    (d : Fin 2) (j : Fin 3) (hd : δ ∈ Ioo (starts z d) (ends z d)) :
    markAngle z (gapLeft d j) < movingAngle z j δ ∧
      movingAngle z j δ < markAngle z (gapRight d j) := by
  have hj : z ∈ Joined.interval := ⟨lo,hi.trans threshold_spec.1.2.le⟩
  have hw := window hj
  have hr := radius_upper hj
  have ht := theta_lower_left lo (high hi)
  fin_cases d
  · change Joined.s z < δ ∧ δ < gamma25 at hd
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
  · change gamma25 < δ ∧ δ < Joined.r z at hd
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

theorem phase_between {z : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    (k : ℕ) (d : Fin 2) (i : Fin (k+1)) (j : Fin 3) :
    markAngle z (gapLeft d j) < movingAngle z j (Tail.phase z k d i) ∧
      movingAngle z j (Tail.phase z k d i) < markAngle z (gapRight d j) := by
  apply movingAngle_between lo hi d j
  apply meshMidpoint_mem
  have hw := window (z := z) ⟨by linarith only [lo],hi.trans threshold_spec.1.2.le⟩
  fin_cases d
  · exact hw.2.1
  · exact hw.2.2

theorem movingAngle_phase_sorted {z : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    (k : ℕ) (d : Fin 2) (j : Fin 3) :
    StrictMono (fun n : Fin (k+1) => movingAngle z j (Tail.phase z k d n)) := by
  have hw := window (z := z) ⟨by linarith only [lo],hi.trans threshold_spec.1.2.le⟩
  have hp : starts z d < ends z d := by
    fin_cases d
    · exact hw.2.1
    · exact hw.2.2
  intro n m hnm
  have hn : (n.val:ℝ) < m.val := by exact_mod_cast hnm
  have hpos : 0 < (ends z d - starts z d)/((k:ℝ)+1) :=
    div_pos (sub_pos.mpr hp) (by positivity)
  have hh := mul_lt_mul_of_pos_right hn hpos
  unfold movingAngle Tail.phase meshMidpoint meshAngle
  push_cast
  linarith only [hh]

def angleAt (z : ℝ) (k : ℕ) : Whole k → ℝ
  | .inl a => markAngle z a
  | .inr (d,i,j) => movingAngle z j (Tail.phase z k d i)

theorem angleAt_mono {z : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    {k : ℕ} {x y : Whole k} (h : mergedRank k x < mergedRank k y) :
    angleAt z k x < angleAt z k y := by
  have hc := cell_le h.le
  rw [merged_eq,merged_eq] at h
  have hs : StrictMono (markAngle z) :=
    (Refined.turn_sorted (by linarith only [lo] : 1/5 ≤ z)
      (by linarith only [high hi] : z ≤ 1/4)).comp keptIndex_sorted
  rcases x with a|⟨d,i,j⟩ <;> rcases y with b|⟨e,n,l⟩
  · apply hs (show a < b from ?_)
    change a.val+1 ≤ b.val+1 at hc
    change (a.val+1)*(k+2)+0 < (b.val+1)*(k+2)+0 at h
    have hn : a.val ≠ b.val := by intro he; rw [he] at h; exact (lt_irrefl _) h
    omega
  · have hab : a ≤ gapLeft e l := by
      change a.val+1 ≤ gapPos e l at hc
      change a.val ≤ gapPos e l - 1
      omega
    exact (hs.monotone hab).trans_lt (phase_between lo hi k e n l).1
  · have hab : gapRight d j ≤ b := by
      change gapPos d j ≤ b.val+1 at hc
      change gapPos d j*(k+2)+(i.val+1) < (b.val+1)*(k+2)+0 at h
      have hn : gapPos d j ≠ b.val+1 := by intro he; rw [he] at h; omega
      change gapPos d j ≤ b.val
      omega
    exact (phase_between lo hi k d i j).2.trans_le (hs.monotone hab)
  · change gapPos d j ≤ gapPos e l at hc
    rcases hc.eq_or_lt with he|ht
    · obtain ⟨rfl,rfl⟩ := slots_unique d e j l he
      change gapPos d j*(k+2)+(i.val+1) < gapPos d j*(k+2)+(n.val+1) at h
      exact movingAngle_phase_sorted lo hi k d j (show i < n by omega)
    · have hab : gapRight d j ≤ gapLeft e l := by
        change gapPos d j ≤ gapPos e l-1
        omega
      exact ((phase_between lo hi k d i j).2.trans_le (hs.monotone hab)).trans
        (phase_between lo hi k e n l).1

end
end Bellman.RightPilot.Arc24.Tail
