import Bellman.SO2.S27.ProperCuts

namespace Bellman.SO2.S27
open Set

def TransferBox.properBinsWith (r : TransferBox) (count : ℕ) : UniformArcBins :=
  { r.properBins with count := count }

def properZonotopeCheckWith (r : TransferBox) (count : ℕ) (allowLateCorner : Bool) : Bool :=
  match properLegBox r with
  | none => false
  | some boxes =>
    let bins := r.properBinsWith count
    decide (0 < bins.width) && midpointsGood bins &&
      boxes.checkSide bins true true && boxes.checkSide bins false allowLateCorner

theorem TransferBox.properRow_sound_with (z : Icc (1/4 : ℝ) S28.e27)
    {r : TransferBox} (hz : r.Z.Contains (z:ℝ))
    (htransfer : r.check = true) (count : ℕ) (allowLateCorner : Bool)
    (hchecked : properZonotopeCheckWith r count allowLateCorner = true) :
    let bins := r.properBinsWith count
    ∃ boxes : ProperForceBoxes, (bins.lo : ℝ) ≤ entryAngle z (branchAngles z).1 ∧
      (branchAngles z).2 ≤ (bins.hi : ℝ) ∧
      boxes.Fits z (S28.splitMass (branchAngles z).2-legA z*cornerMass z (branchAngles z).1)
        (baseMass z (branchAngles z).1 (branchAngles z).2) (cornerMass z (branchAngles z).1) ∧
      midpointsGood bins = true ∧
      boxes.checkSide bins true true = true ∧
      boxes.checkSide bins false allowLateCorner = true := by
  simp only [TransferBox.check,Bool.and_eq_true_iff] at htransfer
  have hu : r.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp htransfer.1.1.1.1 with hb | hb
    · exact rootBoxCheck_sound z hz hb
    · exact sharpRootCheck_sound z hz hb
  have hA := r.angles.check_sound z hz hu htransfer.1.1.1.2
  have hp : (r.properBins.lo : ℝ) ≤ entryAngle z (branchAngles z).1 := by
    have ht := hA.1.2
    have hl := hA.2.1.2
    unfold S28.theta at ht
    dsimp only [entryAngle,TransferBox.properBins]
    push_cast
    linarith only [ht,hl]
  cases hbox : properLegBox r with
  | none => simp [properZonotopeCheckWith,hbox] at hchecked
  | some boxes =>
    have hboxes := properLegBox_sound z hz hu hbox
    simp only [properZonotopeCheckWith,hbox,Bool.and_eq_true_iff] at hchecked
    exact ⟨boxes,hp,hA.2.2.2,hboxes,hchecked.1.1.2,hchecked.1.2,hchecked.2⟩

theorem eventually_fine_mesh (p q : ℝ) (count : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (count:ℝ)*((q-p)/((k:ℝ)+1)) ≤ 1/90000 := by
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (90000*(count:ℝ)*(q-p))
  refine ⟨k₀,fun k hk => ?_⟩
  have hk' : (k₀:ℝ) ≤ k := by exact_mod_cast hk
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
  nlinarith only [hk₀,hk']

end Bellman.SO2.S27
