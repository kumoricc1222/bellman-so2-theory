import Bellman.RightPilot.Continue25.ContactSlope
import Bellman.RightPilot.Arc25.GlobalContinuity
import Bellman.RightPilot.Arc25.Window21

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.Contact
open Arc25 Arc25.Atlas Arc25.Gap
noncomputable section

def band := Icc (213/1000:ℝ) (1707/8000)

theorem positive_denominator {z : ℝ} (hz : z ∈ band) :
    0 < legA z * (legA z * Real.cos (selected z 2) + height z (selected z 2)) := by
  have za : 21/100 ≤ z := by linarith only [hz.1]
  have zb : z ≤ 119/500 := by linarith only [hz.2]
  have ha := legA_pos (show z < 1 by linarith only [zb])
  obtain ⟨hr,hs⟩ := Gap.radius21 za zb
  have hr' : 0 ≤ selected z 2 := by
    unfold gamma25 Gap.r at hr
    linarith only [hr]
  have hs' : selected z 2 ≤ 1 := by
    change selected z 2 ≤ _ at hs
    linarith only [hs]
  have hc : 0 ≤ Real.cos (selected z 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  have hH : 0 < height z (selected z 2) := by
    apply Real.sqrt_pos.mpr
    have h := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (selected z 2))
      (show 0 ≤ z by linarith only [za])
    linarith only [h,zb]
  exact mul_pos ha (add_pos_of_nonneg_of_pos (mul_nonneg ha.le hc) hH)

theorem continuous_balance : ContinuousOn balance band := by
  have hsub : band ⊆ Icc (1709/10000:ℝ) (119/500) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hs (i : Fin 3) : ContinuousOn (fun z => selected z i) band :=
    (continuous_apply i).comp_continuousOn (selected_continuous.mono hsub)
  intro z hz
  have hp := hs 0 z hz
  have hq := hs 1 z hz
  have hr := hs 2 z hz
  have hz' : z < 1 := by linarith only [hz.2]
  have hid : ContinuousWithinAt (fun x : ℝ => x) band z := continuousWithinAt_id
  have ha : ContinuousWithinAt legA band z :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.sub hid)
  have hb : ContinuousWithinAt legB band z :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt hid
  have c := Real.continuous_cos.continuousAt.comp_continuousWithinAt hr
  have s := Real.continuous_sin.continuousAt.comp_continuousWithinAt hr
  have hh : ContinuousWithinAt (fun x => height x (selected x 2)) band z :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.sub (hid.mul (c.pow 2)))
  have hd := ha.mul ((ha.mul c).add hh)
  have hu := (hb.mul (ha.inv₀ (legA_pos hz').ne')).sub
    (s.mul (hd.inv₀ (positive_denominator hz).ne'))
  have hl := Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    ((hp.mul hp).add (hq.mul hq))
  exact (continuousWithinAt_const.mul ((hp.mul hu).sub hq)).add
    ((hl.mul s).mul ((hu.mul hu).add continuousWithinAt_const))

def valueBox (c : Cell) : Option GridInterval := do
  let t ← raw.run (fun i => SlopeBox.const (ι := Fin 1) (Comparison.vars c i))
  return t.val

theorem enclosed {c : Cell} {z : ℝ} (h : c.Contains z (selected z 0) (selected z 1) (selected z 2))
    {J : GridInterval} (hc : valueBox c = some J) : J.Contains (balance z) := by
  let x := ![z, selected z 0, selected z 1, selected z 2]
  have he : raw.eval x = balance z := raw_eval _ _ _ _
  rw [← he]
  simp only [valueBox,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  have hm : ∀ i, (Comparison.vars c i).Contains (x i) := by
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have v : ∀ i, (SlopeBox.const (ι := Fin 1) (Comparison.vars c i)).Encloses
      0 0 (x i) (x i) := fun i => SlopeBox.const_sound _ (hm i)
  exact (Formula.sound v ht).1

theorem pos_of_check {c : Cell} {z : ℝ}
    (h : c.Contains z (selected z 0) (selected z 1) (selected z 2))
    (hc : (valueBox c).any (fun j => decide (0 < j.lo)) = true) : 0 < balance z := by
  cases hj : valueBox c with
  | none => simp [hj] at hc
  | some j =>
    have h' : 0 < j.lo := by simpa [hj] using hc
    exact (div_pos (by exact_mod_cast h') GridInterval.grid_positive).trans_le
      (GridInterval.contains_iff.mp (enclosed h hj)).1

theorem neg_of_check {c : Cell} {z : ℝ}
    (h : c.Contains z (selected z 0) (selected z 1) (selected z 2))
    (hc : (valueBox c).any (fun j => decide (j.hi < 0)) = true) : balance z < 0 := by
  cases hj : valueBox c with
  | none => simp [hj] at hc
  | some j =>
    have h' : j.hi < 0 := by simpa [hj] using hc
    exact (GridInterval.contains_iff.mp (enclosed h hj)).2.trans_lt
      (div_neg_of_neg_of_pos (by exact_mod_cast h') GridInterval.grid_positive)

theorem unique_of_bracket (hl : 0 < balance (213/1000))
    (hr : balance (1707/8000) < 0) :
    ∃! z, z ∈ Ioo (213/1000:ℝ) (1707/8000) ∧ balance z = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (213/1000:ℝ) ≤ 1707/8000)
    continuous_balance (show (0:ℝ) ∈ Icc _ _ from ⟨hr.le,hl.le⟩)
  have hn : 213/1000 < x := hx.1.lt_of_ne (by intro h; rw [h,he] at hl; exact lt_irrefl _ hl)
  have hn' : x < 1707/8000 := hx.2.lt_of_ne (by intro h; rw [← h,he] at hr; exact lt_irrefl _ hr)
  refine ⟨x,⟨⟨hn,hn'⟩,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact balance_decreases.injOn (Ioo_subset_Icc_self hy) hx (hy'.trans he.symm)

end
end Bellman.RightPilot.Continue25.Contact
