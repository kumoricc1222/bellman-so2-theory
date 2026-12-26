import Bellman.SO2.S28.TailAlgebra
import Bellman.SO2.S28.ScalarCertificate

/-! Apply the clean force inequalities directly to arbitrary subsets of
the exact mesh of the active S28 angular interval. -/
namespace Bellman.SO2.S28

open Set

noncomputable def selectMass {k : ℕ} (p q : ℝ) (use : Fin (k+1) → Bool)
    (i : Fin (k+1)) : ℝ :=
  if use i then meshWeight p q k else 0

private theorem select_nonneg {p q : ℝ} (h : p ≤ q) (hw : q-p ≤ Real.pi/2)
    {k : ℕ} (use : Fin (k+1) → Bool) (i : Fin (k+1)) :
    0 ≤ selectMass p q use i := by
  unfold selectMass
  split <;> simp [meshWeight_nonneg h hw k]

private theorem select_le {p q : ℝ} (h : p ≤ q) (hw : q-p ≤ Real.pi/2)
    {k : ℕ} (use : Fin (k+1) → Bool) (i : Fin (k+1)) :
    selectMass p q use i ≤ meshWeight p q k := by
  unfold selectMass
  split <;> simp [meshWeight_nonneg h hw k]

private theorem select_complement {p q : ℝ} {k : ℕ} (use : Fin (k+1) → Bool)
    (i : Fin (k+1)) :
    meshWeight p q k-selectMass p q use i = selectMass p q (fun i => !use i) i := by
  cases h : use i <;> simp [selectMass,h]

private theorem width_gate (z : Icc e27 S29.e28) :
    let θ := Real.arcsin (legB z)
    let δ := (branchAngles z).2-(branchAngles z).1
    (legA z+legB z)*δ ≤ 2*min (Real.sin (θ-δ)) (Real.cos (θ+δ)) := by
  let θ := Real.arcsin (legB z)
  have h := (transfer_margins z).2.2.2.1.le
  have hz := e27_e28_subset_parameterBand z.2
  have h0 : 0 ≤ (z : ℝ) := by linarith only [hz.1]
  have hB := (legs_bounds hz).2.2
  have hsin : Real.sin θ = legB z :=
    Real.sin_arcsin (by linarith only [hB.1]) (by linarith only [hB.2])
  have hcos : Real.cos θ = legA z := by unfold θ; rw [Real.cos_arcsin,legB_sq h0,legA]
  let δ := (branchAngles z).2-(branchAngles z).1
  change (legA z+legB z)*δ ≤ 2*min (Real.sin (θ-δ)) (Real.cos (θ+δ))
  rw [Real.sin_sub,Real.cos_add,hsin,hcos]
  exact h

private theorem mesh_complement {p q : ℝ} {k : ℕ} (use : Fin (k+1) → Bool) :
    tangent p-(∑ i : Fin (k+1), selectMass p q use i • cis (meshMidpoint p q k i.val)) =
      tangent q + ∑ i : Fin (k+1), selectMass p q (fun i => !use i) i • cis (meshMidpoint p q k i.val) := by
  simp_rw [← select_complement use,sub_smul,Finset.sum_sub_distrib]
  rw [sum_meshChords]
  abel

theorem clean_mesh_middle (z : Icc e27 S29.e28)
    (hstrict : (branchAngles z).1 < (branchAngles z).2) {k : ℕ}
    (pending late : Fin (k+1) → Bool) (hle : ∀ i, pending i = true → late i = true) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let τ := legA z*∑ i, selectMass p q late i
    ‖tangent (-q) + (τ : ℂ) - chosen (selectMass p q pending)
      (fun i => meshMidpoint p q k i.val) (atomA z)‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let θ := Real.arcsin (legB z)
  let τ := legA z*∑ i, selectMass p q late i
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let mass (i : Fin (k+1)) := legA z*selectMass p q pending i
  have hband := e27_e28_subset_parameterBand z.2
  have hθ := branch_theta_bounds hband
  have hp := (branchAngles_spec z).1.1
  have hq := (branchAngles_spec z).1.2.2
  have hw : q-p ≤ Real.pi/2 := by linarith only [hp,hq,hθ.2,Real.pi_pos]
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hsel := select_nonneg hstrict.le hw late
  have hm := select_nonneg hstrict.le hw pending
  have hτ : 0 ≤ τ := mul_nonneg ha (Finset.sum_nonneg fun i _ => hsel i)
  have hτu : τ ≤ legA z*(q-p) := by
    apply mul_le_mul_of_nonneg_left _ ha
    calc
      _ ≤ ∑ _ : Fin (k+1), meshWeight p q k :=
        Finset.sum_le_sum fun i _ => select_le hstrict.le hw late i
      _ ≤ _ := by simpa using meshWeight_total_le hstrict.le k
  have hτq : τ ≤ -Real.sin q := hτu.trans (transfer_margins z).1.le
  have hcosq := (sector_angle_mem hband (branchAngles_spec z).1).2
  have hc : 0 ≤ Real.cos q := (Real.cos_pos_of_mem_Ioo
    ⟨hcosq.1,hcosq.2.trans (by positivity)⟩).le
  have hphase (i : Fin (k+1)) : t i+θ ∈ Icc 0 Real.pi := by
    have hi := meshMidpoint_mem hstrict k i
    exact ⟨by linarith only [hp,hi.1],by linarith only [hq,hi.2,hθ.2,Real.pi_pos]⟩
  have hsum : ∑ i, mass i ≤ τ := by
    rw [show τ = ∑ i, legA z*selectMass p q late i from Finset.mul_sum ..]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ha
    by_cases hpi : pending i = true
    · simp [selectMass,hpi,hle i hpi]
    · have he : pending i = false := Bool.eq_false_of_not_eq_true hpi
      simpa only [selectMass,he,Bool.false_eq_true,if_false] using hsel i
  have hh := transferred_middle_norm_le (fun i => t i+θ) mass hτ hτq hc hphase
    (fun i => mul_nonneg ha (hm i)) hsum
  change ‖tangent (-q)+(τ:ℂ)-chosen (selectMass p q pending) t (atomA z)‖ ≤ 1
  rw [chosen_atomA hband]
  exact hh

theorem clean_mesh_terminal (z : Icc e27 S29.e28)
    (hstrict : (branchAngles z).1 < (branchAngles z).2) {k : ℕ}
    (hyp x y : Fin (k+1) → Bool) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let t (i : Fin (k+1)) := meshMidpoint p q k i.val
    ‖tangent q + chosen (selectMass p q hyp) t 1 +
      chosen (selectMass p q x) t (atomB z) - chosen (selectMass p q y) t (atomA z)‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let θ := Real.arcsin (legB z)
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let l := selectMass p q (fun i => !hyp i)
  let r := selectMass p q hyp
  let mx (i : Fin (k+1)) := legB z*selectMass p q x i
  let my (i : Fin (k+1)) := legA z*selectMass p q y i
  let V := tangent q + ∑ i, r i • cis (t i)
  have hband := e27_e28_subset_parameterBand z.2
  have hθ := branch_theta_bounds hband
  have hp := (branchAngles_spec z).1.1
  have hq := (branchAngles_spec z).1.2.2
  have hδ : q-p ≤ θ := by linarith only [hp,hq]
  have hd : q-p ≤ Real.pi/2 := by linarith only [hδ,hθ.2,Real.pi_pos]
  have hd' : θ+(q-p) ≤ Real.pi/2 := by linarith only [hδ,hθ.2]
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  have hV : V = tangent p - ∑ i, l i • cis (t i) := by
    have h := mesh_complement (fun i => !hyp i) (p := p) (q := q)
    simpa only [Bool.not_not, l, V, r, t] using h.symm
  have hnorm : ‖V‖ ≤ 1 := by
    rw [hV]
    exact mesh_arc_norm hstrict.le hd k (fun i => !hyp i)
  have hsize : (∑ i, (mx i+my i)) ≤ (legA z+legB z)*(q-p) := by
    calc
      _ ≤ ∑ _ : Fin (k+1), (legA z+legB z)*meshWeight p q k := by
        apply Finset.sum_le_sum
        intro i _
        rw [add_mul,add_comm (legA z*meshWeight p q k)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (select_le hstrict.le hd x i) hb)
          (mul_le_mul_of_nonneg_left (select_le hstrict.le hd y i) ha)
      _ ≤ _ := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one,mul_left_comm] using
          mul_le_mul_of_nonneg_left (meshWeight_total_le hstrict.le k) (add_nonneg ha hb)
  have hh := clean_post_anchor_force_le hθ.1.le hδ hd' t l r mx my
    (fun i => Ioo_subset_Icc_self (meshMidpoint_mem hstrict k i))
    (select_nonneg hstrict.le hd _) (select_nonneg hstrict.le hd _)
    (fun i => mul_nonneg hb (select_nonneg hstrict.le hd x i))
    (fun i => mul_nonneg ha (select_nonneg hstrict.le hd y i))
    (hsize.trans (width_gate z)) hV rfl hnorm
  change ‖tangent q + chosen r t 1 + chosen (selectMass p q x) t (atomB z) -
    chosen (selectMass p q y) t (atomA z)‖ ≤ 1
  rw [chosen_dir_one,chosen_atomB hband,chosen_atomA hband]
  simpa only [V,mx,my,Finset.sum_add_distrib,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc] using hh

/-- Before the first anchor, the early remaining E mass and the transferred
late E mass occupy disjoint portions of the mesh. -/
theorem clean_mesh_initial (z : Icc e27 S29.e28)
    (hstrict : (branchAngles z).1 < (branchAngles z).2) {k : ℕ}
    (hyp x y late : Fin (k+1) → Bool)
    (hdis : ∀ i, y i = true → late i = false) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let t (i : Fin (k+1)) := meshMidpoint p q k i.val
    ‖tangent p - chosen (selectMass p q hyp) t 1 +
      (∑ i, (legA z*selectMass p q late i) •
        (1-cis (t i+Real.arcsin (legB z)))) +
      (chosen (selectMass p q x) t (atomB z) - chosen (selectMass p q y) t (atomA z))‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let θ := Real.arcsin (legB z)
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let l := selectMass p q hyp
  let r := selectMass p q (fun i => !hyp i)
  let mx (i : Fin (k+1)) := legB z*selectMass p q x i
  let my (i : Fin (k+1)) := legA z*selectMass p q y i
  let ml (i : Fin (k+1)) := legA z*selectMass p q late i
  let τ := ∑ i, ml i
  let V := tangent p - ∑ i, l i • cis (t i)
  have hband := e27_e28_subset_parameterBand z.2
  have hθ := branch_theta_bounds hband
  have hp := (branchAngles_spec z).1.1
  have hq := (branchAngles_spec z).1.2.2
  have hd : q-p ≤ Real.pi/2 := by linarith only [hp,hq,hθ.2,Real.pi_pos]
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  have hm (u : Fin (k+1) → Bool) := select_nonneg hstrict.le hd u
  have hbound (u : Fin (k+1) → Bool) := select_le hstrict.le hd u
  have hlm (i : Fin (k+1)) : 0 ≤ ml i := mul_nonneg ha (hm late i)
  have hτ : 0 ≤ τ := Finset.sum_nonneg (fun i _ => hlm i)
  have hV : V = tangent q + ∑ i, r i • cis (t i) := mesh_complement hyp
  have hnorm : ‖V‖ ≤ 1 := mesh_arc_norm hstrict.le hd k hyp
  have htot : ∑ _ : Fin (k+1), meshWeight p q k ≤ q-p := by
    simpa using meshWeight_total_le hstrict.le k
  have hτq : τ ≤ legA z*(q-p) := by
    calc
      _ ≤ ∑ _ : Fin (k+1), legA z*meshWeight p q k :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound late i) ha
      _ = legA z*(∑ _ : Fin (k+1), meshWeight p q k) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htot ha
  have hcouple (i : Fin (k+1)) : selectMass p q y i+selectMass p q late i ≤ meshWeight p q k := by
    by_cases hy : y i = true
    · have hl := hdis i hy
      simp [selectMass,hy,hl]
    · have hy' := Bool.eq_false_of_not_eq_true hy
      simpa only [selectMass,hy',Bool.false_eq_true,if_false,zero_add] using hbound late i
  have hbudget : ∑ i, (mx i+my i) ≤ (legA z+legB z)*(q-p)-τ := by
    have hfull : (∑ i, (mx i+my i+ml i)) ≤ (legA z+legB z)*(q-p) := by
      calc
        _ ≤ ∑ _ : Fin (k+1), (legA z+legB z)*meshWeight p q k := by
          apply Finset.sum_le_sum
          intro i _
          rw [add_assoc]
          change legB z*selectMass p q x i +
            (legA z*selectMass p q y i+legA z*selectMass p q late i) ≤ _
          rw [← mul_add,add_mul,add_comm (legA z*meshWeight p q k)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hbound x i) hb)
            (mul_le_mul_of_nonneg_left (hcouple i) ha)
        _ = (legA z+legB z)*(∑ _ : Fin (k+1),meshWeight p q k) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left htot (add_nonneg ha hb)
    rw [Finset.sum_add_distrib] at hfull
    exact le_sub_iff_add_le.mpr hfull
  have hu : 0 ≤ q+θ := by linarith only [hp,hstrict]
  have hs : 0 ≤ Real.sin ((q+θ)/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith only [hu]) (by linarith only [hq,hθ.2,Real.pi_pos])
  have ht := transfer_margins z
  have hnormCorrection : τ*Real.sin ((q+θ)/2) ≤ Real.cos ((q+θ)/2-p) :=
    (mul_le_mul_of_nonneg_right hτq hs).trans ht.2.2.2.2.le
  have hh := clean_pre_anchor_force_le hp hstrict.le hq.le hθ hτ hu t l r mx my ml
    (fun i => Ioo_subset_Icc_self (meshMidpoint_mem hstrict k i))
    (hm hyp) (hm _) (fun i => mul_nonneg hb (hm x i)) (fun i => mul_nonneg ha (hm y i))
    hlm le_rfl hbudget (width_gate z) hnormCorrection ht.2.2.1.le rfl hV hnorm
  simp only [chosen_dir_one]
  change ‖V + (∑ i, ml i • (1-cis (t i+θ))) +
    (chosen (selectMass p q x) t (atomB z) - chosen (selectMass p q y) t (atomA z))‖ ≤ 1
  rw [chosen_atomB hband,chosen_atomA hband]
  simpa only [V,mx,my,Finset.sum_add_distrib,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc] using hh

end Bellman.SO2.S28
