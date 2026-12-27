import Bellman.RightPilot.Arc24.Tail.Loads

open Set Filter Bellman.SO2
open scoped Topology
namespace Bellman.RightPilot.Arc24.Tail
open Arc25

/-- Passing the balanced mesh estimate to the full angular interval. -/
theorem chain_of_cuts {z m : ℝ} (hj : z ∈ Joined.interval)
    {N : ℕ} {x : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (τ : ∀ k, Gap.Visit k)
    (ht : ∀ k t, τ k t ≤ N)
    (ha' : ∀ k, m ≤ Gap.atomicA z (fun i => x (τ k (.inl i))))
    (hb' : ∀ k, m ≤ Gap.atomicB z (fun i => x (τ k (.inl i))))
    (hw : ∀ k d i, m ≤ score z (phase z k d i)
      (x (τ k (.inr (d,i,0)))) (x (τ k (.inr (d,i,1)))) (x (τ k (.inr (d,i,2)))))
    (hc : ∀ k j, j < N → ‖cutPrefix (loads z k) (τ k) j‖ ≤ 1+ε k) :
    Joined.mass z * m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  have hz := (Joined.ranges hj).1.2.trans (by norm_num : (1/2:ℝ) < 1)
  have ha := legA_pos hz
  have hr : Joined.r z ≤ 1/4 := (OtherDisk.selected_short hj).2
  have hs : 0 ≤ Joined.s z ∧ Joined.s z < gamma25 ∧ gamma25 < Joined.r z := window hj
  have hsum : (∑ i, (ends z i-starts z i)) = Joined.r z-Joined.s z := by
    simp [Fin.sum_univ_two,starts,ends] <;> ring
  have eq : Joined.mass z * m =
      (legA z * (lam z + nv z) + ∑ i, (ends z i-starts z i))*(m/legA z) := by
    rw [hsum]
    change (lam z + nv z + (Joined.r z-Joined.s z)/legA z) * m = _
    field_simp
    all_goals ring_nf <;> simp
  rw [eq]
  refine window_chain_lower (atoms z) (starts z) (ends z) (fun _ => windowForce z)
    N x (legA z * (lam z + nv z)) (m/legA z) ε τ
    (atoms_balance ⟨(Joined.ranges hj).1.1.le,hz.le⟩) (fun _ => windowForce_balance z)
    ?_ ?_ ht ?_ ?_ ?_ hε
  · intro i
    fin_cases i
    · exact hs.2.1.le
    · exact hs.2.2.le
  · intro i
    fin_cases i <;> simp [starts,ends] <;>
      linarith only [hs.1,hs.2.1,hs.2.2,hr,Real.pi_gt_three]
  · intro k
    rw [show legA z * (lam z + nv z) * (m/legA z) = (lam z + nv z)*m by field_simp <;> ring]
    exact atoms_work hj _ (ha' k) (hb' k)
  · intro k d i
    let v : Fin 3 → ℂ := fun j => x (τ k (.inr (d,i,j)))
    have he : v = ![v 0,v 1,v 2] := by funext j; fin_cases j <;> rfl
    change m/legA z ≤ ∑ j, dot (windowForce z (phase z k d i) j) (v j)
    rw [he,windowForce_score hz]
    exact div_le_div_of_nonneg_right (hw k d i) ha.le
  · exact hc

end Bellman.RightPilot.Arc24.Tail
