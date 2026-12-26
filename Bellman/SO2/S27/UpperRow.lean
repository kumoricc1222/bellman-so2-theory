import Bellman.SO2.S27.ProperRowSound
import Bellman.SO2.S27.RadiusCheck

namespace Bellman.SO2.S27
open Set

structure UpperRow where
  transfer : TransferBox
  weights : S28.ForestWeights
  count : ℕ

def UpperRow.forestCheck (s : UpperRow) : Bool :=
  s.weights.check s.transfer.Z.lo s.transfer.Z.hi S28.bOrders &&
    match s.transfer.angles.massUpper s.transfer.Z s.transfer.U with
    | none => false
    | some m => decide (m ≤ s.weights.mass ∧ m ≤ 2)

def UpperRow.check (s : UpperRow) : Bool :=
  s.transfer.check && s.transfer.lengthCheck && decide (0 < s.count) &&
    properZonotopeCheckWith s.transfer s.count true && s.forestCheck

theorem UpperRow.forestCheck_sound (z : Icc (1/4 : ℝ) S28.e27) (s : UpperRow)
    (hz : s.transfer.Z.Contains (z:ℝ)) (hr : s.transfer.check = true)
    (h : s.forestCheck = true) :
    s.weights.check s.transfer.Z.lo s.transfer.Z.hi S28.bOrders = true ∧
      candidateMass z ≤ (s.weights.mass:ℝ) ∧ candidateMass z ≤ 2 := by
  simp only [TransferBox.check,Bool.and_eq_true_iff] at hr
  have hu : s.transfer.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp hr.1.1.1.1 with hb | hb
    · exact rootBoxCheck_sound z hz hb
    · exact sharpRootCheck_sound z hz hb
  unfold UpperRow.forestCheck at h
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
  cases hmass : s.transfer.angles.massUpper s.transfer.Z s.transfer.U with
  | none => simp [hmass] at hc
  | some m =>
    rw [hmass] at hc
    obtain ⟨h₁,h₂⟩ : m ≤ s.weights.mass ∧ m ≤ 2 := of_decide_eq_true hc
    have hM := s.transfer.angles.massUpper_sound z hz hu hr.1.1.1.2 hmass
    exact ⟨hb,hM.trans (Rat.cast_le.mpr h₁),
      hM.trans (by simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h₂)⟩

end Bellman.SO2.S27
