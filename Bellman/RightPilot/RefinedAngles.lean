import Bellman.SO2.S26.Below30Gate
import Bellman.SO2.S27.AtomicDirections
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined
noncomputable section

/-- Reuse the seventh forest at angle 3π/2 − θ + 7/100.
Its three contact labels are 22, 6, 13. -/
def entry (θ : ℝ) := 7/100 - θ - Real.pi/2

def parameter (z : ℝ) := -2*S28.theta z - entry (S28.theta z)

theorem parameter_eq (z : ℝ) : S27.entryAngle z (parameter z) = entry (S28.theta z) := by
  unfold S27.entryAngle parameter S28.theta
  ring

/-- Angular index of each original forest label. Label 1 wraps around zero. -/
def rank : Fin 25 → Fin 25 := ![0,19,2,3,4,6,1,8,9,10,5,11,12,7,14,15,16,18,13,20,21,22,17,23,24]

def turn (θ : ℝ) : Fin 25 → ℝ :=
  ![0,
    7/100,
    θ-Real.pi/12,
    θ,
    Real.pi/2-θ,
    Real.pi/2-θ+7/100,
    Real.pi/2,
    Real.pi/2+7/100,
    θ-Real.pi/12+Real.pi/2,
    θ+Real.pi/2,
    Real.pi-θ,
    Real.pi-Real.pi/12,
    Real.pi,
    Real.pi+7/100,
    θ-Real.pi/12+Real.pi,
    θ+Real.pi,
    3*Real.pi/2-θ,
    3*Real.pi/2-θ+7/100,
    3*Real.pi/2,
    3*Real.pi/2+7/100,
    θ-Real.pi/12+3*Real.pi/2,
    θ+3*Real.pi/2,
    2*Real.pi-θ,
    2*Real.pi-Real.pi/12,
    2*Real.pi]

theorem turn_sorted {z : ℝ} (lo : 1/5 ≤ z) (hi : z ≤ 1/4) :
    StrictMono (turn (S28.theta z)) := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb : (44/100:ℝ) < legB z := by
    nlinarith only [legB_sq hz.1.le,legB_pos hz.1,lo]
  have ht := hb.trans_le ((S28.theta_sin hz).symm.le.trans (Real.sin_le (S28.theta_mem hz).1.le))
  have h₂ : S28.theta z ≤ Real.pi/6 := by
    unfold S28.theta
    rw [← Real.arcsin_sin (by linarith only [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/6)
      (by linarith only [Real.pi_pos] : Real.pi/6 ≤ Real.pi/2),Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin (by nlinarith only [hi,legB_sq hz.1.le])
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [turn,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.addNat] <;>
    linarith only [ht,h₂,Real.pi_gt_three,Real.pi_lt_four]

set_option maxHeartbeats 1200000 in
theorem turn_label (θ : ℝ) (i : Fin 25) :
    cis (turn θ (rank i)) = cis (S27.labelAngle θ (entry θ) q0 i) := by
  have aux : turn θ (rank i) =
      S27.labelAngle θ (entry θ) q0 i + (if i = 1 then 2*Real.pi else 0) := by
    fin_cases i
    · change 0 = S27.labelAngle θ (entry θ) q0 0 + (if (0 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 3*Real.pi/2+7/100 = S27.labelAngle θ (entry θ) q0 1 + (if (1 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ-Real.pi/12 = S27.labelAngle θ (entry θ) q0 2 + (if (2 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ = S27.labelAngle θ (entry θ) q0 3 + (if (3 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi/2-θ = S27.labelAngle θ (entry θ) q0 4 + (if (4 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi/2 = S27.labelAngle θ (entry θ) q0 5 + (if (5 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 7/100 = S27.labelAngle θ (entry θ) q0 6 + (if (6 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ-Real.pi/12+Real.pi/2 = S27.labelAngle θ (entry θ) q0 7 + (if (7 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ+Real.pi/2 = S27.labelAngle θ (entry θ) q0 8 + (if (8 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi-θ = S27.labelAngle θ (entry θ) q0 9 + (if (9 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi/2-θ+7/100 = S27.labelAngle θ (entry θ) q0 10 + (if (10 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi-Real.pi/12 = S27.labelAngle θ (entry θ) q0 11 + (if (11 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi = S27.labelAngle θ (entry θ) q0 12 + (if (12 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi/2+7/100 = S27.labelAngle θ (entry θ) q0 13 + (if (13 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ-Real.pi/12+Real.pi = S27.labelAngle θ (entry θ) q0 14 + (if (14 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ+Real.pi = S27.labelAngle θ (entry θ) q0 15 + (if (15 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 3*Real.pi/2-θ = S27.labelAngle θ (entry θ) q0 16 + (if (16 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 3*Real.pi/2 = S27.labelAngle θ (entry θ) q0 17 + (if (17 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change Real.pi+7/100 = S27.labelAngle θ (entry θ) q0 18 + (if (18 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ-Real.pi/12+3*Real.pi/2 = S27.labelAngle θ (entry θ) q0 19 + (if (19 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change θ+3*Real.pi/2 = S27.labelAngle θ (entry θ) q0 20 + (if (20 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 2*Real.pi-θ = S27.labelAngle θ (entry θ) q0 21 + (if (21 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 3*Real.pi/2-θ+7/100 = S27.labelAngle θ (entry θ) q0 22 + (if (22 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 2*Real.pi-Real.pi/12 = S27.labelAngle θ (entry θ) q0 23 + (if (23 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
    · change 2*Real.pi = S27.labelAngle θ (entry θ) q0 24 + (if (24 : Fin 25) = 1 then 2*Real.pi else 0)
      simp [S27.labelAngle,entry,q0] <;> ring
  rw [aux]
  split
  · exact cis_periodic _
  · rw [add_zero]

end
end Bellman.RightPilot.Refined
