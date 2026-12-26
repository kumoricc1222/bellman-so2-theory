import Bellman.SO2.S27.TransferRows.All
import Bellman.SO2.S28.CleanMesh

namespace Bellman.SO2.S27
open Set

/-- The available budget for the late E transfer is independent of the
mesh and of the supported points selected for its individual chords. -/
theorem middle_mesh_norm_le (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (pending late : Fin (k+1) → Bool) (hle : ∀ i, pending i = true → late i = true) :
    let θ := S28.theta z
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := S28.splitMass q
    let τ := legA z*∑ i, S28.selectMass p q late i
    ‖baseMass z l q • S28.atomA z - (2*c : ℝ) + ν • cis θ -
      (tangent l-tangent p) - 2*S28.atomB z*(tangent p-tangent q) + (τ : ℂ) -
        ∑ i : Fin (k+1), (legA z*S28.selectMass p q pending i) •
          cis (meshMidpoint p q k i.val+θ)‖ ≤ 1 := by
  let θ := S28.theta z
  let l := (branchAngles z).1
  let p := entryAngle z l
  let q := (branchAngles z).2
  let τ := legA z * ∑ i, S28.selectMass p q late i
  let mass (i : Fin (k+1)) := legA z * S28.selectMass p q pending i
  have hz : (z : ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hθ := S28.theta_mem hz
  have ⟨_,hθl,_,hpq,hq⟩ := branch_angle_constraints z
  have hp : -θ ≤ p := by change -θ ≤ -2*θ-l; change θ ≤ -l at hθl; linarith only [hθl]
  have hwidth : q-p ≤ Real.pi/2 := by
    change q < 0 at hq
    linarith only [hθ.2,hp,hq]
  have hpq : p ≤ q := hpq
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hnonneg (b : Fin (k+1) → Bool) (i : Fin (k+1)) : 0 ≤ S28.selectMass p q b i := by
    unfold S28.selectMass
    split <;> simp [meshWeight_nonneg hpq hwidth k]
  have hsel (i : Fin (k+1)) : S28.selectMass p q late i ≤ meshWeight p q k := by
    unfold S28.selectMass
    split <;> simp [meshWeight_nonneg hpq hwidth k]
  have hτ : 0 ≤ τ := mul_nonneg ha (Finset.sum_nonneg (fun i _ => hnonneg late i))
  have hτq : τ ≤ -Real.sin q := by
    apply le_trans _ (TransferRows.transfer_margins z).1.le
    unfold τ
    refine mul_le_mul_of_nonneg_left (?_ : ∑ i, S28.selectMass p q late i ≤ q-p) ha
    calc
      _ ≤ ∑ _ : Fin (k+1), meshWeight p q k := Finset.sum_le_sum (fun i _ => hsel i)
      _ ≤ q-p := by simpa using meshWeight_total_le hpq k
  have hsum : ∑ i, mass i ≤ τ := by
    unfold τ mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ha
    cases h : pending i
    · simpa only [S28.selectMass,h,Bool.false_eq_true,if_false] using hnonneg late i
    · simp only [S28.selectMass,h,hle i h,if_true,le_refl]
  have hphase (i : Fin (k+1)) : meshMidpoint p q k i.val+θ ∈ Icc 0 Real.pi := by
    rcases eq_or_lt_of_le hpq with he | hpq'
    · have hval : meshMidpoint p q k i.val = p := by simp [meshMidpoint,meshAngle,he.symm] <;> ring
      rw [hval]
      exact ⟨by linarith only [hp],by linarith only [he,hq,hθ.2,Real.pi_pos]⟩
    · have hi := meshMidpoint_mem hpq' k i
      exact ⟨by linarith only [hp,hi.1],by linarith only [hq,hi.2,hθ.2,Real.pi_pos]⟩
  have hcos : 0 ≤ Real.cos q := by change 0 ≤ Real.cos (Real.arcsin _); rw [Real.cos_arcsin]; positivity
  exact middle_sum_norm_le hz (branch_solves_contacts z).1 _ mass hτ hτq hcos hphase
    (fun i => mul_nonneg ha (hnonneg pending i)) hsum

end Bellman.SO2.S27
