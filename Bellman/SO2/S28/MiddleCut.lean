import Bellman.SO2.S28.CutLoads

/-! Between the two anchors, every possible supported mesh cut is a
clean middle force, including simultaneous visits at the first anchor. -/

namespace Bellman.SO2.S28

structure MeshBarriers {k : ℕ} (f m : ℕ) (visit : ForceSource k → ℕ) : Prop where
  before : f < m
  first : visit (.inl 0) = f
  middle : visit (.inl 1) = m
  last : m ≤ visit (.inl 2)
  finalE : m ≤ visit (.inl 3)
  finalX : m ≤ visit (.inl 4)
  initialE : visit (.inl 5) ≤ f
  initialX : visit (.inl 6) ≤ f
  arcs : ∀ σ i j, (meshSlot σ j).barrier f m (visit (.inr (σ,i,j)))

theorem cutArc_full {k : ℕ} (p q : ℝ) (visit : ForceSource k → ℕ)
    (cut : ℕ) (σ : Fin 2) (j : Fin 3) (v : ℂ)
    (h : ∀ i, visit (.inr (σ,i,j)) ≤ cut) :
    cutArc p q visit cut σ j v =
      chosen (fun _ : Fin (k+1) => meshWeight p q k) (fun i => meshMidpoint p q k i.val) v := by
  simp [cutArc,chosen,selectMass,h]

theorem cutArc_empty {k : ℕ} (p q : ℝ) (visit : ForceSource k → ℕ)
    (cut : ℕ) (σ : Fin 2) (j : Fin 3) (v : ℂ)
    (h : ∀ i, cut < visit (.inr (σ,i,j))) :
    cutArc p q visit cut σ j v = 0 := by
  have h' (i : Fin (k+1)) : ¬visit (.inr (σ,i,j)) ≤ cut := not_le.mpr (h i)
  simp [cutArc,chosen,selectMass,h']

theorem middle_prefix_norm_le (z : Set.Icc e27 S29.e28)
    (hpq : (branchAngles z).1 < (branchAngles z).2) {k f m cut : ℕ}
    (visit : ForceSource k → ℕ) (h : MeshBarriers f m visit) (hf : f ≤ cut) (hm : cut < m)
    {n : ℂ} (hn : ‖n‖ = 1) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let τ := lateWeight z p q f visit
    ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (forestMass z p q-splitMass q+τ) (splitMass q-τ) (splitMass q) k i‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let c := splitMass q
  let Λ := forestMass z p q
  let y (i : Fin (k+1)) := decide (visit (.inr (0,i,2)) ≤ cut)
  let pending (i : Fin (k+1)) := decide (cut < visit (.inr (0,i,2)))
  let late (i : Fin (k+1)) := decide (f < visit (.inr (0,i,2)))
  let τ := lateWeight z p q f visit
  let w := fun _ : Fin (k+1) => meshWeight p q k
  let t := fun i : Fin (k+1) => meshMidpoint p q k i.val
  have hz := e27_e28_subset_parameterBand z.2
  have h1 : ¬ visit (.inl 1) ≤ cut := by rw [h.middle]; exact not_le.mpr hm
  have h2 : ¬ visit (.inl 2) ≤ cut := not_le.mpr (hm.trans_le h.last)
  have h3 : ¬ visit (.inl 3) ≤ cut := not_le.mpr (hm.trans_le h.finalE)
  have h4 : ¬ visit (.inl 4) ≤ cut := not_le.mpr (hm.trans_le h.finalX)
  have h0 : visit (.inl 0) ≤ cut := h.first.le.trans hf
  have h5 : visit (.inl 5) ≤ cut := h.initialE.trans hf
  have h6 : visit (.inl 6) ≤ cut := h.initialX.trans hf
  have ha00 (i : Fin (k+1)) : visit (.inr (0,i,0)) ≤ cut :=
    (show visit (.inr (0,i,0)) ≤ f from h.arcs 0 i 0).trans hf
  have ha11 (i : Fin (k+1)) : visit (.inr (1,i,1)) ≤ cut :=
    (show visit (.inr (1,i,1)) ≤ f from h.arcs 1 i 1).trans hf
  have ha01 (i : Fin (k+1)) : cut < visit (.inr (0,i,1)) := hm.trans_le (h.arcs 0 i 1)
  have ha10 (i : Fin (k+1)) : cut < visit (.inr (1,i,0)) := hm.trans_le (h.arcs 1 i 0)
  have ha12 (i : Fin (k+1)) : cut < visit (.inr (1,i,2)) := hm.trans_le (h.arcs 1 i 2)
  change ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (Λ-c+τ) (c-τ) c k i‖ ≤ 1
  rw [mesh_prefix_norm_in_frame _ _ _ hn,mesh_prefix_expansion hz]
  simp only [cutAtom,h0,h1,h2,h3,h4,h5,h6,if_true,if_false,add_zero,zero_add,
    cutArc_full p q visit cut 0 0 1 ha00,cutArc_empty p q visit cut 0 1 (atomB z) ha01,
    cutArc_empty p q visit cut 1 0 1 ha10,cutArc_full p q visit cut 1 1 (atomB z) ha11,
    cutArc_empty p q visit cut 1 2 (atomA z) ha12,sub_zero]
  have hτ : τ = legA z*∑ i, selectMass p q late i := by
    simp [τ,lateWeight,selectMass,late]
  have htail := clean_middle_identity hz (congrArg Prod.fst (branchAngles_spec z).2)
    w t (selectMass p q y) (selectMass p q late) (sum_meshChords p q k)
  rw [← hτ] at htail
  have hpend : (fun i => w i-selectMass p q y i) = selectMass p q pending := by
    funext i
    by_cases hi : visit (.inr (0,i,2)) ≤ cut
    · simp [w,y,pending,selectMass,hi, not_lt.mpr hi]
    · simp [w,y,pending,selectMass,hi,lt_of_not_ge hi]
  rw [hpend] at htail
  have hnorm := clean_mesh_middle z hpq pending late (fun i hi =>
    decide_eq_true (hf.trans_lt (of_decide_eq_true hi)))
  dsimp only at hnorm
  rw [← hτ] at hnorm
  rw [← norm_neg]
  convert hnorm using 2
  change -((c : ℂ) + -((Λ-c+τ) • atomA z) + (c-τ) • atomB z +
    (chosen w t 1 - chosen (selectMass p q y) t (atomA z) + chosen w t (atomB z))) = _
  rw [← htail]
  abel

end Bellman.SO2.S28
