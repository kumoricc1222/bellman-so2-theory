import Bellman.RightPilot.Arc25.Window21
import Bellman.RightPilot.Arc25.Chords
import Bellman.RightPilot.Arc25.Atoms
import Bellman.RightPilot.Arc25.WindowForces

open Set Filter Bellman.SO2
open scoped Topology
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- Two subwindows keep the marked angle as an exact mesh node. -/
def starts (z : ℝ) : Fin 2 → ℝ := ![s z,gamma25]
def ends (z : ℝ) : Fin 2 → ℝ := ![gamma25,r z]
def phase (z : ℝ) (k : ℕ) (d : Fin 2) (i : Fin (k+1)) :=
  meshMidpoint (starts z d) (ends z d) k i.val

abbrev Visit (k : ℕ) := MeshSource 6 2 k → ℕ

def loads (z : ℝ) (k : ℕ) :=
  windowLoad (atoms z) (starts z) (ends z) (fun _ => windowForce z) k

/-- The force of a chronological prefix is within ε of an oriented
difference of two cyclic prefix values. Both cuts may be in the same gap. -/
def RealizesCut (z ε : ℝ) (F : ℂ) : Prop :=
  ∃ i j : Fin 23, i ≤ j ∧ AllowedPair i j ∧ ∃ v w : ℂ,
    Encloses z i v ∧ Encloses z j w ∧ (‖F-(w-v)‖ ≤ ε ∨ ‖F-(v-w)‖ ≤ ε)

/-- The still-required geometry of the visits, with no norm bound or
length comparison assumed. Vertices are in the manuscript frame. -/
structure Visits (z m : ℝ) (N : ℕ) (x : ℕ → ℂ) (k : ℕ) (ε : ℝ) (τ : Visit k) : Prop where
  finite : ∀ i, τ i ≤ N
  first : m ≤ atomicA z (fun i => x (τ (.inl i)))
  second : m ≤ atomicB z (fun i => x (τ (.inl i)))
  window : ∀ d i, m ≤ score z (phase z k d i)
    (x (τ (.inr (d,i,0)))) (x (τ (.inr (d,i,1)))) (x (τ (.inr (d,i,2))))
  cuts : ∀ j < N, RealizesCut z ε (cutPrefix (loads z k) τ j)

theorem cut_bound {z ε : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {F : ℂ} (h : RealizesCut z ε F) : ‖F‖ ≤ 1+ε := by
  obtain ⟨i,j,hij,hm,v,w,hv,hw,he⟩ := h
  exact shared_cut lo hi hij hm hv hw he

structure AtomSigns (z : ℝ) : Prop where
  start : 0 ≤ kap z
  post : 0 ≤ lam z
  middle : 0 ≤ nv z
  last : 0 ≤ et z

theorem shared_signs {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) : AtomSigns z := by
  obtain ⟨⟨hk,_,hl,hn,he⟩,_⟩ := selected_profiles lo hi
  exact ⟨hk,hl,hn,he⟩

/-- A cut bound and the four nonnegative atom coefficients suffice
independently of the partition used to justify a cut. -/
theorem chain_of_cuts {z m : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (pos : AtomSigns z) {N : ℕ} {x : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (τ : ∀ k, Visit k)
    (ht : ∀ k t, τ k t ≤ N)
    (ha' : ∀ k, m ≤ atomicA z (fun i => x (τ k (.inl i))))
    (hb' : ∀ k, m ≤ atomicB z (fun i => x (τ k (.inl i))))
    (hw : ∀ k d i, m ≤ score z (phase z k d i)
      (x (τ k (.inr (d,i,0)))) (x (τ k (.inr (d,i,1)))) (x (τ k (.inr (d,i,2)))))
    (hc : ∀ k j, j < N → ‖cutPrefix (loads z k) (τ k) j‖ ≤ 1+ε k) :
    mass z (P z) (r z) (s z) * m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  have hz : z < 1 := by linarith only [hi]
  have ha := legA_pos hz
  have hr : r z ≤ 17/100 := (radius21 lo hi).2
  have hs : 0 ≤ s z ∧ s z < gamma25 ∧ gamma25 < r z := window21 lo hi
  have hsum : (∑ i, (ends z i-starts z i)) = r z-s z := by
    simp [Fin.sum_univ_two,starts,ends] <;> ring
  have eq : mass z (P z) (r z) (s z) * m =
      (legA z * (lam z + nv z) + ∑ i, (ends z i-starts z i))*(m/legA z) := by
    rw [hsum]
    change (lam z + nv z + 1 / legA z * (r z-s z)) * m = _
    rw [← mul_div_assoc, eq_div_iff ha.ne']
    field_simp
    all_goals ring_nf <;> simp
  rw [eq]
  refine window_chain_lower (atoms z) (starts z) (ends z) (fun _ => windowForce z)
    N x (legA z * (lam z + nv z)) (m/legA z) ε τ
    (atoms_balance ⟨by linarith only [lo],hz.le⟩) (fun _ => windowForce_balance z)
    ?_ ?_ ht ?_ ?_ ?_ hε
  · intro i
    fin_cases i
    · exact hs.2.1.le
    · exact hs.2.2.le
  · intro i
    fin_cases i <;> simp [starts,ends] <;>
      linarith only [hs.1,hs.2.1,hs.2.2,hr,Real.pi_gt_three]
  · intro k
    rw [show legA z * (lam z + nv z) * (m/legA z) = (lam z + nv z)*m by field_simp; ring]
    exact atoms_work_of_signs pos.start pos.post pos.middle pos.last _ (ha' k) (hb' k)
  · intro k d i
    let v : Fin 3 → ℂ := fun j => x (τ k (.inr (d,i,j)))
    have he : v = ![v 0,v 1,v 2] := by funext j; fin_cases j <;> rfl
    change m/legA z ≤ ∑ j, dot (windowForce z (phase z k d i) j) (v j)
    rw [he,windowForce_score hz]
    exact div_le_div_of_nonneg_right (hw k d i) ha.le
  · exact hc

theorem chain_lower {z m : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {N : ℕ} {x : ℕ → ℂ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ k, ∃ τ : Visit k, Visits z m N x k (ε k) τ) :
    mass z (P z) (r z) (s z) * m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  choose τ hτ using h
  exact chain_of_cuts (by linarith only [lo]) hi (shared_signs lo hi) hε τ
    (fun k => (hτ k).finite) (fun k => (hτ k).first) (fun k => (hτ k).second)
    (fun k => (hτ k).window) (fun k j hj => cut_bound lo hi ((hτ k).cuts j hj))

end
end Bellman.RightPilot.Arc25.Gap
