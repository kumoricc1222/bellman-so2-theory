import Bellman.SO2.S28.ProperCoarse
import Bellman.SO2.S28.CleanCuts

/-! Group the fine mesh by rational angle bins, and shrink every bin by a
common factor so its coefficient fits the certified zonotope. -/
namespace Bellman.SO2.S28
open Set

private theorem exists_uniform_bin {L d x : ℝ} {n : ℕ} (hd : 0 < d)
    (hL : L ≤ x) (hR : x < L+(n:ℝ)*d) :
    ∃ i : ℕ, i < n ∧ x ∈ Icc (L+(i:ℝ)*d) (L+((i:ℝ)+1)*d) := by
  induction n with
  | zero => norm_num at hR; linarith only [hR,hL]
  | succ n ih =>
    by_cases h : x < L+(n:ℝ)*d
    · obtain ⟨i,hi,hbin⟩ := ih h
      exact ⟨i,hi.trans (Nat.lt_succ_self _),hbin⟩
    · exact ⟨n,Nat.lt_succ_self _,not_lt.mp h,by simpa only [Nat.cast_succ] using hR.le⟩

theorem ProperRow.exists_bins (r : ProperRow) {p q : ℝ}
    (hpq : p < q) {k : ℕ} (hp : (r.pBox.lo : ℝ) ≤ p) (hq : q ≤ (r.qBox.hi : ℝ)) :
    ∃ bin : Fin (k+1) → ℕ, ∀ i, bin i < pieces ∧
      meshMidpoint p q k i.val ∈ Icc
        ((r.pBox.lo : ℝ)+(bin i:ℝ)*(r.binWidth:ℝ))
        ((r.pBox.lo : ℝ)+((bin i:ℝ)+1)*(r.binWidth:ℝ)) := by
  have hwidth : (r.width : ℝ) = (r.qBox.hi : ℝ)-(r.pBox.lo : ℝ) := by simp [ProperRow.width]
  have hbinWidth : (r.binWidth : ℝ) = (r.width : ℝ)/pieces := by simp [ProperRow.binWidth]
  have hpCount : 0 < (pieces : ℝ) := by norm_num [pieces]
  have hd : 0 < (r.binWidth : ℝ) := by
    rw [hbinWidth,hwidth]
    exact div_pos (by linarith only [hp,hq,hpq]) hpCount
  have hright : (r.pBox.lo : ℝ)+(pieces : ℝ)*(r.binWidth : ℝ) = (r.qBox.hi : ℝ) := by
    rw [hbinWidth,← mul_div_assoc, mul_div_cancel_left₀ _ hpCount.ne',hwidth]
    ring
  have hex (i : Fin (k+1)) := exists_uniform_bin (n := pieces) hd
    (hp.trans (meshMidpoint_mem hpq k i).1.le)
    (by rw [hright]; exact (meshMidpoint_mem hpq k i).2.trans_le hq)
  choose bin h using hex
  exact ⟨bin,h⟩

private theorem midpoint_bin_error (r : ProperRow) {x : ℝ} {j : ℕ}
    (hx : x ∈ Icc ((r.pBox.lo : ℝ)+(j:ℝ)*(r.binWidth:ℝ))
      ((r.pBox.lo : ℝ)+((j:ℝ)+1)*(r.binWidth:ℝ))) :
    |x-(r.midpoint j : ℝ)| ≤ (r.binWidth : ℝ)/2 := by
  rw [abs_le]
  have hc : (r.midpoint j : ℝ) = (r.pBox.lo : ℝ)+((j:ℝ)+1/2)*(r.binWidth:ℝ) := by
    simp [ProperRow.midpoint]
  rw [hc]
  constructor <;> linarith only [hx.1,hx.2]

noncomputable def binMass {ι : Type*} (s : Finset ι) (bin : ι → ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  ∑ _ ∈ s.filter (fun i => bin i = j), w

theorem sum_binMass {ι : Type*} (s : Finset ι) (bin : ι → ℕ) (w : ℝ) {n : ℕ}
    (hbin : ∀ i ∈ s, bin i < n) :
    ∑ j ∈ Finset.range n, binMass s bin w j = ∑ _ ∈ s,w := by
  simp only [binMass,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (bin i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp [Finset.mem_range.mpr (hbin i hi)]

theorem sum_bin_smul {ι : Type*} (s : Finset ι) (bin : ι → ℕ)
    (q : ℕ → ℂ) (w ρ : ℝ) {n : ℕ} (hbin : ∀ i ∈ s, bin i < n) :
    ∑ i ∈ s, (ρ*w) • q (bin i) =
      ∑ j ∈ Finset.range n, (ρ*binMass s bin w j) • q j := by
  simp only [binMass,Finset.mul_sum,Finset.sum_smul,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (bin i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp [Finset.mem_range.mpr (hbin i hi)]

noncomputable def ProperRow.binCoeff (r : ProperRow) {ι : Type*}
    (s : Finset ι) (bin : ι → ℕ) (w ρ : ℝ) (j : ℕ) : ℝ :=
  ρ*binMass s bin w j/(r.binWidth : ℝ)

theorem ProperRow.binCoeff_mul (r : ProperRow) {ι : Type*}
    (s : Finset ι) (bin : ι → ℕ) (w ρ : ℝ) (hd : 0 < (r.binWidth : ℝ)) (j : ℕ) :
    r.binCoeff s bin w ρ j*(r.binWidth : ℝ) = ρ*binMass s bin w j := by
  exact div_mul_cancel₀ _ hd.ne'

theorem ProperRow.binCoeff_mem (r : ProperRow) {p q : ℝ} (hpq : p < q) (hquad : q-p ≤ Real.pi/2)
    {k : ℕ} (s : Finset (Fin (k+1))) (bin : Fin (k+1) → ℕ)
    (hbin : ∀ i, meshMidpoint p q k i.val ∈ Icc
      ((r.pBox.lo : ℝ)+(bin i:ℝ)*(r.binWidth:ℝ))
      ((r.pBox.lo : ℝ)+((bin i:ℝ)+1)*(r.binWidth:ℝ)))
    (hd : 0 < (r.binWidth : ℝ)) (j : ℕ) :
    r.binCoeff s bin (meshWeight p q k)
      ((r.binWidth:ℝ)/((r.binWidth:ℝ)+(q-p)/(k+1))) j ∈ Icc (0:ℝ) 1 := by
  let d := (r.binWidth : ℝ)
  let η := (q-p)/((k:ℝ)+1)
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hpq.le) (by positivity)
  have hpos : 0 < d+η := add_pos_of_pos_of_nonneg hd hη
  have hlr : (r.pBox.lo : ℝ)+(j:ℝ)*d ≤ (r.pBox.lo : ℝ)+((j:ℝ)+1)*d := by
    linarith only [hd]
  have hM := selected_bin_mass hpq.le hlr (s.filter (fun i => bin i = j)) (by
    intro i hi
    simpa only [(Finset.mem_filter.mp hi).2] using hbin i)
  let M := binMass s bin (meshWeight p q k) j
  have hM' : M ≤ d+η := by unfold M binMass; linarith only [hM]
  have hm0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => meshWeight_nonneg hpq.le hquad k
  change (d/(d+η)*M/d) ∈ Icc (0:ℝ) 1
  have hs : d/(d+η)*M/d = M/(d+η) := by field_simp [hd.ne',hpos.ne']; ring
  rw [hs]
  exact ⟨div_nonneg hm0 hpos.le,(div_le_one hpos).mpr hM'⟩

theorem ProperRow.bin_approx (r : ProperRow) {p q : ℝ} (hpq : p < q) (hquad : q-p ≤ Real.pi/2)
    {k : ℕ} (s : Finset (Fin (k+1))) (bin : Fin (k+1) → ℕ) (D : ℂ)
    (hbin : ∀ i, bin i < pieces ∧ meshMidpoint p q k i.val ∈ Icc
      ((r.pBox.lo : ℝ)+(bin i:ℝ)*(r.binWidth:ℝ))
      ((r.pBox.lo : ℝ)+((bin i:ℝ)+1)*(r.binWidth:ℝ)))
    (hd : 0 < (r.binWidth : ℝ)) (hW : q-p ≤ (r.width : ℝ)) :
    let w := meshWeight p q k
    let d := (r.binWidth : ℝ)
    let η := (q-p)/((k:ℝ)+1)
    let W := (r.width : ℝ)
    let ρ := d/(d+η)
    ‖(∑ i ∈ s, w • (cis (meshMidpoint p q k i.val)*D)) -
      ∑ j ∈ Finset.range pieces, (r.binCoeff s bin w ρ j*d) • (cis (r.midpoint j)*D)‖ ≤
      ((1-ρ)*W + W*d/2)*‖D‖ := by
  dsimp only
  let w := meshWeight p q k
  let d := (r.binWidth : ℝ)
  let η := (q-p)/((k:ℝ)+1)
  let W := (r.width : ℝ)
  let ρ := d/(d+η)
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let X (i : Fin (k+1)) := cis (t i)*D
  let Y (i : Fin (k+1)) := cis (r.midpoint (bin i))*D
  let e := d/2*‖D‖
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hpq.le) (by positivity)
  have hpos : 0 < d+η := add_pos_of_pos_of_nonneg hd hη
  have hρ : 0 ≤ ρ := div_nonneg hd.le hpos.le
  have hρ1 : ρ ≤ 1 := (div_le_one hpos).mpr (le_add_of_nonneg_right hη)
  have hw : 0 ≤ w := meshWeight_nonneg hpq.le hquad k
  have hM : (∑ _ ∈ s,w) ≤ W := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw))
    exact (by simpa using (meshWeight_total_le hpq.le k).trans hW)
  have he (i : Fin (k+1)) : ‖X i-Y i‖ ≤ e := by
    dsimp only [X,Y,e]
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((cis_dist_le_angle_diff _ _).trans (midpoint_bin_error r (hbin i).2)) (norm_nonneg _)
  have hX (i : Fin (k+1)) : ‖X i‖ = ‖D‖ := by simp [X,norm_mul,norm_cis]
  have hraw := ArcMesh.rescale_error s (0:ℂ) 0 X Y (fun _ => w) (fun _ => e)
    0 ρ le_rfl hρ hρ1 (fun _ _ => hw) (fun i _ => he i)
  simp only [zero_smul,zero_add,smul_zero,mul_zero,zero_mul,hX] at hraw
  change ‖(∑ i ∈ s, w • (cis (t i)*D)) -
      ∑ j ∈ Finset.range pieces, (r.binCoeff s bin w ρ j*d) • (cis (r.midpoint j)*D)‖ ≤
      ((1-ρ)*W+W*d/2)*‖D‖
  have hc (j : ℕ) : r.binCoeff s bin w ρ j*d = ρ*binMass s bin w j :=
    r.binCoeff_mul s bin w ρ hd j
  simp only [hc]
  rw [←sum_bin_smul s bin (fun j => cis (r.midpoint j)*D) w ρ (fun i _ => (hbin i).1)]
  apply hraw.trans
  rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
  calc
    _ ≤ (1-ρ)*(W*‖D‖) + (ρ*W)*e := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
        (sub_nonneg.mpr hρ1)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hρ)
        (mul_nonneg (div_nonneg hd.le (by norm_num)) (norm_nonneg _)))
    _ ≤ _ := by
      rw [show ((1-ρ)*W+W*d/2)*‖D‖ = (1-ρ)*(W*‖D‖)+W*e by dsimp [e]; ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
        ((sub_nonneg.mpr hpq.le).trans hW) hρ1)
        (mul_nonneg (div_nonneg hd.le (by norm_num)) (norm_nonneg _))) _

end Bellman.SO2.S28
