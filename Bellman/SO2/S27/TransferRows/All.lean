import Bellman.SO2.S27.TransferRows.Part0
import Bellman.SO2.S27.TransferRows.Part1
import Bellman.SO2.S27.TransferRows.Part2
import Bellman.SO2.S27.TransferRows.Part3
import Bellman.SO2.S27.TransferRows.Part4
import Bellman.SO2.S27.TransferRows.Part5

namespace Bellman.SO2.S27.TransferRows
open Set

private def rows := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5

private theorem verified : rows.all TransferBox.check = true := by
  simp only [rows,List.all_append,part0_verified,part1_verified,part2_verified,
    part3_verified,part4_verified,part5_verified,Bool.and_self]

def consecutive (lo hi : ℚ) : List TransferBox → Bool
  | [] => decide (lo = hi)
  | r::rs => decide (lo = r.Z.lo ∧ lo ≤ r.Z.hi) && consecutive r.Z.hi hi rs

set_option maxRecDepth 40000 in
private theorem covers : consecutive (1/4) (388/1250) rows = true := by decide +kernel

theorem consecutive_sound {z : ℝ} {lo hi : ℚ} {rs : List TransferBox}
    (hc : consecutive lo hi rs = true) (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ))
    (hlt : lo < hi) : ∃ r ∈ rs, r.Z.Contains z := by
  induction rs generalizing lo with
  | nil =>
    have h : lo = hi := of_decide_eq_true hc
    exact (hlt.ne h).elim
  | cons r rs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨he,_⟩ : lo = r.Z.lo ∧ lo ≤ r.Z.hi := of_decide_eq_true ha
    by_cases h : z ≤ (r.Z.hi : ℝ)
    · exact ⟨r,List.mem_cons_self,he ▸ hlo,h⟩
    · have h' : r.Z.hi < hi := Rat.cast_lt.mp ((lt_of_not_ge h).trans_le hhi)
      obtain ⟨r',hm,hc⟩ := ih hb (lt_of_not_ge h).le h'
      exact ⟨r',List.mem_cons_of_mem _ hm,hc⟩

/-- Pick an enclosing certified transfer row for any branch parameter. -/
theorem exists_checked_transfer_row (z : Icc (1/4 : ℝ) S28.e27) :
    ∃ r ∈ rows, r.Z.Contains (z:ℝ) ∧ r.check = true := by
  obtain ⟨r,hr,hzr⟩ := consecutive_sound (z := (z:ℝ)) covers
    (by norm_num; exact z.2.1)
    (by norm_num; linarith only [z.2.2,S28.e27_mem_Ioo.2]) (by norm_num)
  exact ⟨r,hr,hzr,List.all_eq_true.mp verified r hr⟩

private def projectionBoxCheck (r : TransferBox) : Bool :=
  let θ := r.angles.θ.hi
  let l := r.angles.l.lo
  let q := r.angles.q.hi
  let Δ := q+r.angles.l.hi+2*θ
  decide (q ≤ -13/50 ∧ q+θ ≤ 29/100 ∧ -4/5 ≤ l ∧ θ+q-l ≤ 11/10 ∧
    ((r.Z.hi ≤ 7/25 ∧ Δ ≤ 4/25 ∧ q-l ≤ 53/100) ∨
     (7/25 ≤ r.Z.lo ∧ Δ ≤ 29/100 ∧ q-l ≤ 43/100)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem projectionBoxes_checked : rows.all projectionBoxCheck = true := by decide +kernel

/-- Rational estimates for clean outer-window budgets, including the
correlation between arc width and total angular width. -/
theorem projection_box_bounds (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let θ := S28.theta z
    let Δ := q-entryAngle z l
    q ≤ -13/50 ∧ q+θ ≤ 29/100 ∧ -4/5 ≤ l ∧ θ+q-l ≤ 11/10 ∧
    (((z:ℝ) ≤ 7/25 ∧ Δ ≤ 4/25 ∧ q-l ≤ 53/100) ∨
     (7/25 ≤ (z:ℝ) ∧ Δ ≤ 29/100 ∧ q-l ≤ 43/100)) := by
  obtain ⟨r,hr,hz,hchecked⟩ := exists_checked_transfer_row z
  have hc := List.all_eq_true.mp projectionBoxes_checked r hr
  have check := hchecked
  simp only [TransferBox.check,Bool.and_eq_true_iff] at check
  have hu : r.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp check.1.1.1.1 with hb | hb
    · exact rootBoxCheck_sound z hz hb
    · exact sharpRootCheck_sound z hz hb
  have ha := r.angles.check_sound z hz hu check.1.1.1.2
  have hq := ha.2.2.2
  have hl := ha.2.1.1
  have hl' := ha.2.1.2
  have hθ := ha.1.2
  have hz₀ := hz.1
  have hz₁ := hz.2
  have hP : r.angles.q.hi ≤ -13/50 ∧ r.angles.q.hi+r.angles.θ.hi ≤ 29/100 ∧
      -4/5 ≤ r.angles.l.lo ∧ r.angles.θ.hi+r.angles.q.hi-r.angles.l.lo ≤ 11/10 ∧
      ((r.Z.hi ≤ 7/25 ∧ r.angles.q.hi+r.angles.l.hi+2*r.angles.θ.hi ≤ 4/25 ∧
        r.angles.q.hi-r.angles.l.lo ≤ 53/100) ∨
       (7/25 ≤ r.Z.lo ∧ r.angles.q.hi+r.angles.l.hi+2*r.angles.θ.hi ≤ 29/100 ∧
        r.angles.q.hi-r.angles.l.lo ≤ 43/100)) := of_decide_eq_true hc
  rcases hP with ⟨Q,U,L,W,G⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hQ : (r.angles.q.hi:ℝ) ≤ -(13:ℝ)/50 := by exact_mod_cast (show r.angles.q.hi ≤ (-13:ℚ)/50 from Q)
    exact hq.trans hQ
  · have hU := Rat.cast_le (K := ℝ).mpr U
    push_cast at hU
    linarith only [hU,hq,hθ]
  · have hL := Rat.cast_le (K := ℝ).mpr L
    push_cast at hL
    linarith only [hL,hl]
  · have hW := Rat.cast_le (K := ℝ).mpr W
    push_cast at hW
    linarith only [hW,hq,hl,hθ]
  · have hΔ : (branchAngles z).2-entryAngle z (branchAngles z).1 ≤
        (r.angles.q.hi:ℝ)+r.angles.l.hi+2*r.angles.θ.hi := by
      unfold entryAngle
      unfold S28.theta at hθ
      linarith only [hq,hl',hθ]
    rcases G with ⟨a,b,c⟩ | ⟨a,b,c⟩
    all_goals
      have ha := Rat.cast_le (K := ℝ).mpr a
      have hb := Rat.cast_le (K := ℝ).mpr b
      have hc := Rat.cast_le (K := ℝ).mpr c
      push_cast at ha hb hc
      first | (left; exact ⟨hz₁.trans ha,by linarith only [hb,hΔ],by linarith only [hc,hq,hl]⟩) |
        (right; exact ⟨ha.trans hz₀,by linarith only [hb,hΔ],by linarith only [hc,hq,hl]⟩)

/-- The transfer mass and the middle unit-disk budget hold uniformly on
S27, including the two branch endpoints. -/
theorem transfer_margins (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let Δ := q-entryAngle z l
    let ν := cornerMass z l
    let c := S28.splitMass q
    legA z * Δ < -Real.sin q ∧ 0 < baseMass z l q-c ∧
      legA z * ν + legA z * Δ < c := by
  obtain ⟨r,_,hz,hr⟩ := exists_checked_transfer_row z
  exact r.sound z hz hr

end Bellman.SO2.S27.TransferRows
