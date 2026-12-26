import Bellman.SO2.S28.LowerReduction
import Bellman.SO2.S28.ForceWork

/-! Every mesh certificate can be realized at actual support vertices of a
short traversal. Passing to arbitrarily fine meshes gives the full mass. -/
namespace Bellman.SO2.S28

open Set Filter
open scoped Topology ENNReal
open S29 (Mark)
open S29.Mark

def meshSlot (σ : Fin 2) (j : Fin 3) : Slot :=
  if σ = 0 then ![Slot.firstHyp,Slot.terminalX,Slot.initialE] j
  else ![Slot.thirdHyp,Slot.initialX,Slot.terminalE] j

theorem meshSlot_normal {z : ℝ} (hz : z ∈ parameterBand) (p q φ : ℝ) {k : ℕ}
    (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3) :
    arcNormal z p q (cis φ) σ i j =
      cis (φ+(meshSlot σ j).angle (Real.arcsin (legB z)) (meshMidpoint p q k i.val)) := by
  rw [cis_add,Slot.direction_eq _ hz]
  fin_cases σ <;> fin_cases j <;> simp [arcNormal,arcDirection,meshSlot,markDirection] <;> ring

noncomputable def MeshVisits {xs : List ℂ} {k : ℕ}
    (pt : Mark → ℂ) (arc : Fin 2 → Fin (k+1) → Fin 3 → ℂ) : ForceSource k → ℕ
  | .inl j => xs.idxOf (pt (atomMark j))
  | .inr (σ,i,j) => xs.idxOf (arc σ i j)

noncomputable def lateWeight {k : ℕ} (z p q : ℝ) (f : ℕ) (visit : ForceSource k → ℕ) : ℝ :=
  legA z * ∑ i : Fin (k+1), if f < visit (.inr (0,i,2)) then meshWeight p q k else 0

def BaseBarriers {xs : List ℂ} (A : Anchors xs) (pt : Mark → ℂ) : Prop :=
  xs.idxOf (pt r) ≤ A.first.val ∧ xs.idxOf (pt s) ≤ A.first.val ∧
    A.middle.val ≤ xs.idxOf (pt p) ∧ A.middle.val ≤ xs.idxOf (pt q)

/-- The force inequality needed only for sufficiently fine meshes whose
supports obey the A time restrictions. -/
def MeshPrefixBound (z : Icc e27 S29.e28) : Prop :=
  ∃ k₀, ∀ (k : ℕ), k₀ ≤ k →
    ∀ (f m : ℕ) (visit : ForceSource k → ℕ) (φ : ℝ),
      f < m →
      visit (.inl 0) = f → visit (.inl 1) = m → m ≤ visit (.inl 2) →
      m ≤ visit (.inl 3) → m ≤ visit (.inl 4) →
      visit (.inl 5) ≤ f → visit (.inl 6) ≤ f →
      (∀ σ i j, (meshSlot σ j).barrier f m (visit (.inr (σ,i,j)))) →
      ∀ cut,
      let p := (branchAngles z).1
      let q := (branchAngles z).2
      let τ := lateWeight z p q f visit
      ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
        meshLoad z p q (cis φ) (forestMass z p q-splitMass q+τ) (splitMass q-τ) (splitMass q) k i‖ ≤ 1

private theorem getD_chain {xs : List ℂ} (hne : xs ≠ []) :
    chainLength xs = ∑ j ∈ Finset.range (xs.length-1), ‖xs.getD (j+1) 0-xs.getD j 0‖ := by
  have hl : 0 < xs.length := List.length_pos_iff.mpr hne
  have hxs : xs = (List.range ((xs.length-1)+1)).map (fun i => xs.getD i 0) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,Option.getD_some]
  conv_lhs => rw [hxs]
  rw [chainLength_range_map]

theorem a_case_of_mesh_prefix (z : Icc e27 S29.e28)
    (hpref : MeshPrefixBound z) (hstrict : (z : ℝ) < S29.e28) :
    ACaseLowerBound z := by
  classical
  intro xs A pt m hpt hn he hmin hm hsupport hold hbarrier
  let p₀ := (branchAngles z).1
  let q₀ := (branchAngles z).2
  let n := cis A.angle
  let f := A.first.val
  let middle := A.middle.val
  have hnotEmpty : xs ≠ [] := fun h => by simpa [h] using A.first.isLt
  have hK : IsCompact {x | x ∈ xs} := (List.finite_toSet _).isCompact
  have hneK : ({x | x ∈ xs} : Set ℂ).Nonempty := ⟨xs.get A.first,List.get_mem _ _⟩
  have hz := e27_e28_subset_parameterBand z.2
  have hz₀ : 0 ≤ (z : ℝ) := by linarith only [hz.1]
  have hz₁ : (z : ℝ) ≤ 1 := by linarith only [hz.2]
  have hpq : p₀ < q₀ := lt_of_le_of_ne (branchAngles_spec z).1.2.1
    (fun h => hstrict.ne ((branch_right_event z).1 h))
  have hθ := branch_theta_bounds hz
  have hp : -Real.arcsin (legB z) ≤ p₀ := (branchAngles_spec z).1.1
  have hq : q₀ < 0 := (branchAngles_spec z).1.2.2
  have hwidth : q₀-p₀ ≤ Real.pi/2 := by linarith only [hp,hq,hθ.2,Real.pi_pos]
  obtain ⟨k₀,hk₀⟩ := hpref
  have hmesh (k : ℕ) (hk : k₀ ≤ k) :
      (forestMass z p₀ q₀+2*((k : ℝ)+1)*meshWeight p₀ q₀ k)*m ≤ chainLength xs := by
    choose arc ha using fun (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3) =>
      support_attained hK hneK (arcNormal z p₀ q₀ n σ i j)
    let visit : ForceSource k → ℕ := MeshVisits (xs := xs) pt arc
    let τ := lateWeight z p₀ q₀ f visit
    let x (i : ℕ) : ℂ := xs.getD i 0
    let N := xs.length-1
    have vf : visit (.inl 0) = f := by
      change xs.idxOf (pt F) = f
      rw [hpt.1,List.get_eq_getElem,List.idxOf_getElem hn]
    have vm : visit (.inl 1) = middle := by
      change xs.idxOf (pt M) = middle
      rw [hpt.2.1,List.get_eq_getElem,List.idxOf_getElem hn]
    have vt : middle ≤ visit (.inl 2) := by
      change middle ≤ xs.idxOf (pt T)
      rw [hpt.2.2.1,List.get_eq_getElem,List.idxOf_getElem hn]
      exact A.middle_lt_last.le
    have hvs (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3) :
        (meshSlot σ j).barrier f middle (visit (.inr (σ,i,j))) := by
      have hi := meshMidpoint_mem hpq k i
      have hu : meshMidpoint p₀ q₀ k i.val ∈ Ioo (-Real.arcsin (legB z)) 0 :=
        ⟨hp.trans_lt hi.1,hi.2.trans hq⟩
      have hh := (ha σ i j).2
      rw [meshSlot_normal hz] at hh
      exact hbarrier (meshSlot σ j) _ hu _ (ha σ i j).1
        (fun y hy => (dot_le_support hK hy _).trans_eq hh.symm)
    have hvisit_mem (v : ForceSource k) : visit v < xs.length := by
      cases v with
      | inl j => exact List.idxOf_lt_length (hpt.2.2.2 _).1
      | inr j => exact List.idxOf_lt_length (ha j.1 j.2.1 j.2.2).1
    have hv' (v : ForceSource k) : visit v ≤ N := by
      have h := hvisit_mem v
      dsimp [N]; omega
    have hget (y : ℂ) (hy : y ∈ xs) : x (xs.idxOf y) = y := by
      have hi := List.idxOf_lt_length hy
      simp only [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_idxOf hi]
    have hτ : 0 ≤ τ := by
      unfold τ lateWeight
      apply mul_nonneg (Real.sqrt_nonneg _)
      exact Finset.sum_nonneg fun i _ => by split <;> simp [meshWeight_nonneg hpq.le hwidth k]
    have hτu : τ ≤ legA z*(q₀-p₀) := by
      unfold τ lateWeight
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      calc
        _ ≤ ∑ _ : Fin (k+1), meshWeight p₀ q₀ k :=
          Finset.sum_le_sum fun i _ => by split <;> simp [meshWeight_nonneg hpq.le hwidth k]
        _ ≤ _ := by simpa using meshWeight_total_le hpq.le k
    have hmargin := transfer_margins z
    have h1 : 0 ≤ forestMass z p₀ q₀-splitMass q₀+τ := by
      dsimp [forestMass,splitMass]
      have hcos := (sector_angle_mem hz (branchAngles_spec z).1).2
      have hqsin := Real.sin_neg_of_neg_of_neg_pi_lt hcos.2
        (hcos.1.trans' (by linarith only [Real.pi_pos]))
      change Real.sin q₀ < 0 at hqsin
      linarith only [hmargin.2.1,hτ,hqsin]
    have h2 : 0 ≤ splitMass q₀-τ := by
      dsimp [splitMass]
      have hd : 0 ≤ legA z*(q₀-p₀) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hpq.le)
      linarith only [hmargin.1,hτu,hd]
    have hmass := mesh_load_work_bound hz₀ hz₁ hpq.le hwidth h1 h2 n k x visit N hv'
      (hsupport n (norm_cis _)) (hsupport (-n) (by simp [n])) pt hpt.contacts
      (fun j => hget _ (hpt.2.2.2 _).1)
      (fun σ i j => by
        change dot _ (x (xs.idxOf (arc σ i j))) = _
        rw [hget _ (ha σ i j).1]
        exact (ha σ i j).2)
      (fun σ i => hsupport _ (by split <;> simp [n,norm_mul]))
      (fun cut _ => hk₀ k hk f middle visit A.angle A.first_lt_middle vf vm vt
        hold.2.2.1 hold.2.2.2 hold.1 hold.2.1 hvs cut)
    rw [getD_chain hnotEmpty]
    exact (by convert hmass using 1; ring)
  have hlim := ((mesh_mass_tendsto hpq).const_mul 2).const_add (forestMass z p₀ q₀) |>.mul_const m
  have hε : ∀ᶠ (k : ℕ) in atTop,
      (forestMass z p₀ q₀+2*(((k : ℝ)+1)*meshWeight p₀ q₀ k))*m ≤ chainLength xs := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    simpa only [mul_assoc] using hmesh k hk
  have h := le_of_tendsto hlim hε
  exact h

theorem candidate_optimal_of_mesh_prefix (z : Icc e27 S29.e28) (hpref : MeshPrefixBound z) :
    EscapesAt z (candidate z) ∧ ∀ γ, Rectifiable γ → EscapesAt z γ → length (candidate z) ≤ length γ := by
  refine ⟨candidate_escapes z, fun γ hr he => ?_⟩
  rcases eq_or_lt_of_le z.2.2 with h | h
  · rw [candidate_attains_at_right h]
    exact sInf_le ⟨γ,he,hr,rfl⟩
  · rw [length_candidate]
    exact lower_of_a_case z (a_case_of_mesh_prefix z hpref h) γ hr he

theorem exact_of_mesh_prefix (z : Icc e27 S29.e28) (hpref : MeshPrefixBound z) :
    optimum z = length (candidate z) := by
  have h := candidate_optimal_of_mesh_prefix z hpref
  apply le_antisymm
  · exact sInf_le ⟨candidate z, h.1, candidate_rectifiable z, rfl⟩
  · apply le_sInf
    rintro l ⟨γ, hγ, hr, rfl⟩
    exact h.2 γ hr hγ

end Bellman.SO2.S28
