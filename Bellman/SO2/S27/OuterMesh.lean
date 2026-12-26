import Bellman.SO2.S27.OuterBudgets
import Bellman.SO2.S27.VirtualArc
import Bellman.SO2.S28.CleanMesh

namespace Bellman.SO2.S27
open Set
open S28 (selectMass)

private theorem selected_virtual_norm {l p q θ ν : ℝ} (h : OuterAngles l p q θ)
    (hd : tangent l-tangent p = ν • cis (-θ)) (k : ℕ)
    (use : Fin (k+1) → Bool) (corner : Bool) :
    ‖tangent l - (∑ i, selectMass p q use i • cis (meshMidpoint p q k i.val)) -
      (if corner then ν else 0) • cis (-θ)‖ ≤ 1 := by
  let c (i : ℕ) : ℝ := if hi : i < k+1 then if use ⟨i,hi⟩ then 1 else 0 else 0
  let s : ℝ := if corner then 1 else 0
  have hc (i : ℕ) (hi : i < k+1) : c i ∈ Icc (0 : ℝ) 1 := by
    cases he : use ⟨i,hi⟩ <;> norm_num [c,hi,he]
  have hs : s ∈ Icc (0 : ℝ) 1 := by cases corner <;> norm_num [s]
  have hw : q-l ≤ Real.pi/2 := by linarith only [h.total_width,h.theta]
  have hn := initial_virtual_force_le ((meshAngle_mono h.ordered k).monotoneOn (Iic (k+1)))
    (by simpa only [meshAngle_zero] using h.entry)
    (by simpa only [meshAngle_last] using hw) hc hs
  rw [meshAngle_zero] at hn
  simp_rw [meshChord,neg_smul,smul_neg,Finset.sum_neg_distrib,← sub_eq_add_neg,smul_smul] at hn
  rw [← Fin.sum_univ_eq_sum_range (fun i => (c i*meshWeight p q k) • cis (meshMidpoint p q k i))] at hn
  have he (i : Fin (k+1)) : c i * meshWeight p q k = selectMass p q use i := by
    cases hu : use i <;> simp [c,i.isLt,hu,selectMass]
  simp only [he] at hn
  have hrev : tangent p-tangent l = -(ν • cis (-θ)) := by rw [← hd,neg_sub]
  rw [hrev] at hn
  cases corner <;> simpa [s,sub_eq_add_neg] using hn

/-- The clean outer field on the exact chord mesh. The virtual chord can
appear on either side of the cut. Transferred and retained E sources
use disjoint positions. At the terminal cut the transferred set is empty. -/
theorem clean_outer_mesh_norm_le (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (hyp x y late : Fin (k+1) → Bool) (corner cornerLeg : Bool)
    (hdis : ∀ i, y i = true → late i = false) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let θ := S28.theta z
    let ν := cornerMass z l
    let t (i : Fin (k+1)) := meshMidpoint p q k i.val
    ‖(tangent l - (∑ i, selectMass p q hyp i • cis (t i)) -
        (if corner then ν else 0) • cis (-θ)) +
      (∑ i, (legA z*selectMass p q late i) • (1-cis (t i+θ))) +
      ((∑ i, ((legB z*selectMass p q x i) • cis (t i+θ-Real.pi/2) +
        (legA z*selectMass p q y i) • (-cis (t i+θ)))) +
        (if cornerLeg then legB z*ν else 0) • cis (-(Real.pi/2)))‖ ≤ 1 := by
  intro l p q θ ν t
  have ⟨h,hentry⟩ := outerAngles_branch z
  change OuterAngles l p q θ at h
  change -θ ≤ p at hentry
  have hd : tangent l-tangent p = ν • cis (-θ) := corner_force_eq_chord z l
  have hw : q-p ≤ Real.pi/2 := by linarith only [h.total_width,h.entry,h.theta]
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  have hν : 0 ≤ ν := by
    obtain ⟨_,hθl,hl,_,_⟩ := branch_angle_constraints z
    change 0 ≤ 2*Real.sin (-θ-l)
    change θ ≤ -l at hθl
    change -l ≤ Real.pi/4 at hl
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith only [hθl]) (by linarith only [h.theta,hl,Real.pi_pos]))
  have ht (i) : t i ∈ Icc p q := by
    rcases eq_or_lt_of_le h.ordered with he | he
    · have hval : t i = p := by
        change meshMidpoint p q k i.val = p
        simp [meshMidpoint,meshAngle,he.symm] <;> ring
      simp [hval,he]
    · exact Ioo_subset_Icc_self (meshMidpoint_mem he k i)
  let T : Option (Fin (k+1)) → ℝ := fun i => i.elim (-θ) t
  let early : Option (Fin (k+1)) → ℝ :=
    fun i => i.elim (if corner then ν else 0) (selectMass p q hyp)
  let lateHyp : Option (Fin (k+1)) → ℝ :=
    fun i => i.elim (if !corner then ν else 0) (selectMass p q fun j => !hyp j)
  let v := tangent l - (∑ i, selectMass p q hyp i • cis (t i)) -
    (if corner then ν else 0) • cis (-θ)
  have h0 := meshWeight_nonneg h.ordered hw k
  have hSel (u : Fin (k+1) → Bool) (i) : selectMass p q u i ∈ Icc 0 (meshWeight p q k) := by
    cases hu : u i <;> simp [selectMass,hu,h0]
  have hT (i) : T i ∈ Icc l q := by
    cases i with
    | none =>
      change -θ ∈ Icc l q
      exact ⟨by have hle := h.entry; change l ≤ -2*θ-l at hle; linarith only [hle], hentry.trans h.ordered⟩
    | some i => exact ⟨h.entry.trans (ht i).1,(ht i).2⟩
  have he (i) : 0 ≤ early i := by
    cases i with
    | none => cases corner <;> simp [early,hν]
    | some i => exact (hSel hyp i).1
  have hf (i) : 0 ≤ lateHyp i := by
    cases i with
    | none => cases corner <;> simp [lateHyp,hν]
    | some i => exact (hSel (fun j => !hyp j) i).1
  have hleft : v = tangent l-∑ i, early i • cis (T i) := by
    rw [Fintype.sum_option]
    dsimp [v,early,T]
    abel
  have htot : (∑ i, (early i • cis (T i) + lateHyp i • cis (T i))) = tangent l-tangent q := by
    rw [Fintype.sum_option]
    have hs (i : Fin (k+1)) : selectMass p q hyp i + selectMass p q (fun j => !hyp j) i =
        meshWeight p q k := by cases hu : hyp i <;> simp [selectMass,hu]
    simp only [early,lateHyp,T,Option.elim_none,Option.elim_some,← add_smul,hs,t,sum_meshChords]
    cases corner <;> simp [← hd] <;> abel
  have hright : v = tangent q+∑ i, lateHyp i • cis (T i) := by
    rw [Finset.sum_add_distrib] at htot
    rw [hleft]
    linear_combination -htot
  let mx (i) := legB z*selectMass p q x i
  let my (i) := legA z*selectMass p q y i
  let moved (i) := legA z*selectMass p q late i
  let τ := ∑ i, moved i
  let w := (legA z+legB z)*(q-p)+legB z*ν
  let cornerLoad := if cornerLeg then legB z*ν else 0
  have hm (i) : 0 ≤ moved i := mul_nonneg ha (hSel late i).1
  have hτ : 0 ≤ τ := Finset.sum_nonneg fun i _ => hm i
  have htot' : ∑ _ : Fin (k+1), meshWeight p q k ≤ q-p := by simpa using meshWeight_total_le h.ordered k
  have hτmax : τ ≤ legA z*(q-p) := by
    dsimp only [τ,moved]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hSel late i).2 ha).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htot' ha)
  have hc : cornerLoad ∈ Icc 0 (legB z*ν) := by cases cornerLeg <;> simp [cornerLoad,mul_nonneg hb hν]
  have hsize : (∑ i, (mx i+my i)) + cornerLoad ≤ w-τ := by
    have hrow (i : Fin (k+1)) : selectMass p q y i+selectMass p q late i ≤ meshWeight p q k := by
      cases hy : y i
      · simpa only [selectMass,hy,Bool.false_eq_true,if_false,zero_add] using (hSel late i).2
      · simp [selectMass,hy,hdis i hy]
    have hi (i : Fin (k+1)) : mx i+my i+moved i ≤ (legA z+legB z)*meshWeight p q k := by
      dsimp only [mx,my,moved]
      rw [add_assoc,← mul_add,add_comm (legA z),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hSel x i).2 hb) (mul_le_mul_of_nonneg_left (hrow i) ha)
    have hsum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i).trans
      (show (∑ _ : Fin (k+1), (legA z+legB z)*meshWeight p q k) ≤ (legA z+legB z)*(q-p) by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left htot' (add_nonneg ha hb))
    rw [Finset.sum_add_distrib (g := moved)] at hsum
    exact le_sub_iff_add_le.mpr (by simpa only [w,τ,add_right_comm] using add_le_add hsum hc.2)
  have ⟨hwidth,hsmall,hχ⟩ := clean_outer_budgets z
  have hU : 0 ≤ q+θ := by linarith only [hentry,h.ordered]
  have hU' : q+θ ≤ Real.pi/2 := by linarith only [h.total_width,h.entry,h.ordered,h.stop]
  have hsin : 0 ≤ Real.sin ((q+θ)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hU]) (by linarith only [hU',Real.pi_pos])
  exact clean_outer_norm_le h hentry T early lateHyp hT he hf hleft hright
    (selected_virtual_norm h hd k hyp corner) t mx my moved ht
    (fun i => mul_nonneg hb (hSel x i).1) (fun i => mul_nonneg ha (hSel y i).1) hm hc.1 hτ le_rfl
    hsize hwidth ((mul_le_mul_of_nonneg_right hτmax hsin).trans hχ) hsmall

end Bellman.SO2.S27
