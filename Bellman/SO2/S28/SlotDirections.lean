import Bellman.SO2.S28.ContactOrders
import Bellman.SO2.S28.Support

/-! Outward normal directions for the seven marks and the six inserted arc
contacts. The cut is at the common normal of the two upper anchors. -/

namespace Bellman.SO2.S28

open S29 (Mark)
open S29.Mark
open Set

noncomputable def markAngle (θ : ℝ) : Mark → ℝ
  | T => 0
  | p => θ
  | q => θ+Real.pi/2
  | M => Real.pi
  | r => θ+Real.pi
  | s => θ+3*Real.pi/2
  | F => 2*Real.pi

noncomputable def Slot.angle (θ α : ℝ) : Slot → ℝ
  | .initialX => α+θ+3*Real.pi/2
  | .initialE => α+θ+Real.pi
  | .firstHyp => α+2*Real.pi
  | .terminalX => α+θ+Real.pi/2
  | .terminalE => α+θ
  | .thirdHyp => α+Real.pi

noncomputable def Slot.tagAngle (slot : Slot) (θ α : ℝ) : Option Mark → ℝ
  | none => slot.angle θ α
  | some m => markAngle θ m

theorem branch_theta_bounds {z : ℝ} (hz : z ∈ parameterBand) :
    Real.arcsin (legB z) ∈ Ioo 0 (Real.pi/4) := by
  have hb := (legs_bounds hz).2.2
  have hb_sq := legB_sq (show 0 ≤ z by linarith only [hz.1])
  refine ⟨Real.arcsin_pos.2 (by linarith only [hb.1]),?_⟩
  apply (Real.arcsin_lt_iff_lt_sin' (show Real.pi/4 ∈ Ioc (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)).2
  rw [Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← sq_lt_sq₀ (by linarith only [hb.1]) (by positivity), hb_sq, div_pow, hs]
  linarith only [hz.2]

theorem mark_directions_sorted {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi/4)) :
    S29.cycle.Pairwise (fun u v => markAngle θ u < markAngle θ v) := by
  simp [S29.cycle, markAngle, List.pairwise_cons]
  repeat' (first | apply And.intro | linarith only [hθ.1,hθ.2,Real.pi_pos])

/-- At an interior angle of the active arc the extra normal lies strictly
between its indicated neighbors. Only the end anchors share a direction. -/
theorem slot_directions_sorted (slot : Slot) {θ α : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi/4)) (hα : α ∈ Ioo (-θ) 0) :
    slot.cycle.Pairwise (fun u v => slot.tagAngle θ α u < slot.tagAngle θ α v) := by
  cases slot <;> simp [Slot.cycle, Slot.tagAngle, Slot.angle, markAngle, List.pairwise_cons] <;>
    repeat' (first | apply And.intro | linarith only [hθ.1,hθ.2,hα.1,hα.2,Real.pi_pos])

noncomputable def markDirection (a b : ℝ) : Mark → ℂ
  | T | F => 1
  | M => -1
  | p => -secondNormal a b
  | q => firstNormal a b
  | r => secondNormal a b
  | s => -firstNormal a b

theorem markDirection_eq {z : ℝ} (hz : z ∈ parameterBand) (m : Mark) :
    markDirection (legA z) (legB z) m = cis (markAngle (Real.arcsin (legB z)) m) := by
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  have hsn := Real.sin_arcsin (show -1 ≤ legB z by linarith only [(legs_bounds hz).2.2.1])
    (show legB z ≤ 1 by linarith only [(legs_bounds hz).2.2.2])
  have hcs : Real.cos (Real.arcsin (legB z)) = legA z := by
    rw [Real.cos_arcsin, hb, legA]
  have hs : cis (Real.arcsin (legB z)) = ⟨legA z, legB z⟩ := by
    apply Complex.ext <;> simp [hsn,hcs]
  have hpi : cis Real.pi = -1 := cis_pi
  have hπ₂ : cis (Real.pi/2) = Complex.I := by
    apply Complex.ext <;> simp
  cases m
  · simp [markDirection, markAngle, cis_zero]
  · rw [markAngle, hs]
    apply Complex.ext <;> simp [markDirection, secondNormal]
  · rw [markAngle, cis_add, hs, hπ₂]
    apply Complex.ext <;> simp [markDirection, firstNormal, Complex.mul_re, Complex.mul_im]
  · simp [markDirection, markAngle, cis_pi]
  · rw [markAngle, cis_add, hs, hpi]
    apply Complex.ext <;> simp [markDirection, secondNormal, Complex.mul_re, Complex.mul_im]
  · rw [markAngle, show 3*Real.pi/2 = Real.pi+Real.pi/2 by ring, cis_add, cis_add,
      hs, hpi,hπ₂]
    apply Complex.ext <;> simp [markDirection, firstNormal, Complex.mul_re, Complex.mul_im]
  · rw [markAngle, ← show Real.pi+Real.pi = 2*Real.pi by ring, cis_add, hpi]
    norm_num [markDirection]

/-- The prescribed slot represents the stated rotated forest normal,
before multiplying by the upper anchor normal. -/
theorem Slot.direction_eq (slot : Slot) {z : ℝ} (hz : z ∈ parameterBand) (α : ℝ) :
    cis (slot.angle (Real.arcsin (legB z)) α) =
      cis α * markDirection (legA z) (legB z)
        (match slot with
        | .initialX => s | .initialE => r | .firstHyp => F
        | .terminalX => q | .terminalE => p | .thirdHyp => M) := by
  cases slot <;> rw [markDirection_eq hz, ← cis_add] <;> unfold Slot.angle markAngle <;> congr 1 <;> ring

end Bellman.SO2.S28
