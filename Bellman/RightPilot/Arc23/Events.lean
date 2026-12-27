import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set
namespace Bellman.RightPilot.Arc23.Events
noncomputable section

/-- Eliminants with the sign convention positive to the left of each root. -/
def lower (z : ℝ) := 512*z^4 - 1200*z^3 + 980*z^2 - 325*z + 35
def upper (z : ℝ) := 15 - 134*z + 400*z^2 - 576*z^3 + 416*z^4 - 128*z^5

theorem lower_decreases : StrictAntiOn lower (Iic (1/4 : ℝ)) := by
  have form (z : ℝ) : lower z =
      512*(1/4-z)^4 + 688*(1/4-z)^3 + 272*(1/4-z)^2 + 28*(1/4-z) - 7/4 := by
    unfold lower
    ring
  intro x _ y hy h
  have hp : 0 ≤ 1/4-y := sub_nonneg.mpr hy
  rw [form, form]
  gcongr

theorem upper_decreases : StrictAntiOn upper (Iic (1/4 : ℝ)) := by
  have form (z : ℝ) : upper z =
      128*(1/4-z)^5 + 256*(1/4-z)^4 + 240*(1/4-z)^3 + 104*(1/4-z)^2 +
        37/2*(1/4-z) - 1 := by
    unfold upper
    ring
  intro x _ y hy h
  have hp : 0 ≤ 1/4-y := sub_nonneg.mpr hy
  rw [form, form]
  gcongr

private theorem isolate {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : 0 < f a) (hb : f b < 0) :
    ∃ z ∈ Ioo a b, f z = 0 := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le,ha.le⟩
  exact ⟨z,⟨hz.1.lt_of_ne (by rintro rfl; exact ha.ne' he),
    hz.2.lt_of_ne (by rintro rfl; exact hb.ne he)⟩,he⟩

theorem lower_exists : ∃ z ∈ Ioo (20724201573709/10^14 : ℝ) (20724201573712/10^14),
    lower z = 0 :=
  isolate (by norm_num) (by unfold lower; fun_prop) (by norm_num [lower]) (by norm_num [lower])

def left := lower_exists.choose

theorem left_spec : left ∈ Ioo (20724201573709/10^14 : ℝ) (20724201573712/10^14) ∧
    lower left = 0 := lower_exists.choose_spec

theorem left_mem : left ∈ Iic (1/4 : ℝ) := left_spec.1.2.le.trans (by norm_num)

theorem lower_zero {z : ℝ} (hz : z ≤ 1/4) : lower z = 0 ↔ z = left :=
  ⟨fun h => lower_decreases.injOn hz left_mem (h.trans left_spec.2.symm),
    fun h => h.symm ▸ left_spec.2⟩

theorem upper_exists : ∃ z ∈ Ioo (20726964769546/10^14 : ℝ) (20726964769547/10^14),
    upper z = 0 :=
  isolate (by norm_num) (by unfold upper; fun_prop) (by norm_num [upper]) (by norm_num [upper])

def right := upper_exists.choose

theorem right_spec : right ∈ Ioo (20726964769546/10^14 : ℝ) (20726964769547/10^14) ∧
    upper right = 0 := upper_exists.choose_spec

theorem right_mem : right ∈ Iic (1/4 : ℝ) := right_spec.1.2.le.trans (by norm_num)

theorem upper_zero {z : ℝ} (hz : z ≤ 1/4) : upper z = 0 ↔ z = right :=
  ⟨fun h => upper_decreases.injOn hz right_mem (h.trans right_spec.2.symm),
    fun h => h.symm ▸ right_spec.2⟩

theorem left_lt_right : left < right := by
  linarith only [left_spec.1.2, right_spec.1.1]

theorem active_iff {z : ℝ} (hz : z ≤ 1/4) :
    lower z ≤ 0 ∧ 0 ≤ upper z ↔ z ∈ Icc left right := by
  have hz' : z ∈ Iic (1/4 : ℝ) := hz
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨le_of_not_gt (fun h => by linarith only [hl, lower_decreases hz' left_mem h, left_spec.2]),
      le_of_not_gt (fun h => by linarith only [hu, upper_decreases right_mem hz' h, right_spec.2])⟩
  · rintro ⟨hl,hu⟩
    exact ⟨(lower_decreases.antitoneOn left_mem hz' hl).trans_eq left_spec.2,
      right_spec.2.symm.trans_le (upper_decreases.antitoneOn hz' right_mem hu)⟩

end
end Bellman.RightPilot.Arc23.Events
