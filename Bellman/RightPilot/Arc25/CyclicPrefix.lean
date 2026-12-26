import Bellman.RightPilot.Arc25.Trace
import Bellman.RightPilot.Arc25.PrefixSum
import Bellman.RightPilot.Arc25.Blocks

open Set Filter Bellman.SO2
open scoped Topology
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

private theorem cut_mesh (z : ℝ) (k : ℕ) (i : Fin 23) (m : ℕ) (d : Fin 2) (g : ℕ) :
    meshAngle (starts z d) (ends z d) k (takeCount k i m g) =
      cutAngle (starts z d) (ends z d)
        (![meshAngle (s z) gamma25 k m, meshAngle gamma25 (r z) k m] d) g i.val := by
  unfold takeCount cutAngle
  split_ifs
  · exact meshAngle_last _ _ _
  · fin_cases d <;> rfl
  · exact meshAngle_zero _ _ _

private theorem node_mem {p q : ℝ} (hpq : p ≤ q) {m k : ℕ} (hm : m ≤ k+1) :
    meshAngle p q k m ∈ Icc p q := by
  have h := meshAngle_mono hpq k
  exact ⟨by simpa only [meshAngle_zero] using h (Nat.zero_le m),
    by simpa only [meshAngle_last] using h hm⟩

/-- Exact enclosure of the finite normal prefix, for both endpoints
and every interior mesh cut. -/
theorem before_enclosed {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (k : ℕ) (i : Fin 23) (m : ℕ) (hm : m ≤ k+1) :
    Encloses z i (∑ t ∈ before k i m, loads z k t) := by
  have hw : 0 ≤ s z ∧ s z < gamma25 ∧ gamma25 < r z := window21 lo hi
  have hl := node_mem hw.2.1.le hm
  have hh := node_mem hw.2.2.le hm
  obtain ⟨h0,h1,h2,h3,h4,h5,hx⟩ := trace_atoms lo hi
  rw [sum_before lo hi k i m hm]
  simp_rw [cut_mesh]
  have he := trace_eval (profile z) (s z) gamma25 (r z)
    (meshAngle (s z) gamma25 k m) (meshAngle gamma25 (r z) k m)
    (afterQ z) (direction (B z-P z)) (beforeF z) (atoms z) h0 h1 h2 h3 h4 h5 hx i
  refine (congrArg (Encloses z i) he).mpr ?_
  exact trace_enclosed (hw.2.1.trans hw.2.2).le
    ⟨hl.1,hl.2.trans hw.2.2.le⟩ ⟨hw.2.1.le.trans hh.1,hh.2⟩ i

/-- A chronological cut selects a contiguous block of normal labels,
or its complement. The positions of both cuts are allowed to vary. -/
def BlockAt {k : ℕ} (τ : Visit k) (n : ℕ) : Prop :=
  ∃ (i j : Fin 23) (p q : ℕ), i ≤ j ∧ AllowedPair i j ∧ p ≤ k+1 ∧ q ≤ k+1 ∧
    (i = j → p ≤ q) ∧
    ((∀ t, τ t ≤ n ↔ t ∈ before k j q ∧ t ∉ before k i p) ∨
     (∀ t, τ t ≤ n ↔ ¬ (t ∈ before k j q ∧ t ∉ before k i p)))

theorem before_mono {i j : Fin 23} {p q k : ℕ} (h : i ≤ j)
    (hp : p ≤ k+1) (he : i = j → p ≤ q) : before k i p ⊆ before k j q := by
  classical
  intro t ht
  rw [before,Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _,?_⟩
  have hh := ht.2
  rcases t with a|⟨d,b,w⟩
  · exact le_trans (show atomPos a ≤ i.val from hh) h
  · change b.val < takeCount k i p (gapPos d w) at hh
    change b.val < takeCount k j q (gapPos d w)
    unfold takeCount at hh ⊢
    split_ifs at hh ⊢ <;> omega

theorem block_cut {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {k n : ℕ} {τ : Visit k} (h : BlockAt τ n) :
    RealizesCut z 0 (cutPrefix (loads z k) τ n) := by
  obtain ⟨i,j,p,q,hij,ha,hp,hq,he,hc⟩ := h
  exact realizesCut_of_nested _ _ _ _ _ (before_mono hij hp he)
    (windowLoad_balance (atoms z) (starts z) (ends z) (fun _ => windowForce z) k
      (atoms_balance ⟨by linarith only [lo],by linarith only [hi]⟩)
      (fun _ => windowForce_balance z)) hc hij ha
    (before_enclosed (by linarith only [lo]) hi k i p hp) (before_enclosed (by linarith only [lo]) hi k j q hq)

/-- S25 lower bound for this class of finite support visits.
There is no approximate force or norm hypothesis. -/
theorem block_lower {z m : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {N : ℕ} {x : ℕ → ℂ} (τ : ∀ k, Visit k)
    (ht : ∀ k t, τ k t ≤ N)
    (ha : ∀ k, m ≤ atomicA z (fun i => x (τ k (.inl i))))
    (hb : ∀ k, m ≤ atomicB z (fun i => x (τ k (.inl i))))
    (hw : ∀ k d i, m ≤ score z (phase z k d i)
      (x (τ k (.inr (d,i,0)))) (x (τ k (.inr (d,i,1)))) (x (τ k (.inr (d,i,2)))))
    (hc : ∀ k n, n < N → BlockAt (τ k) n) :
    mass z (P z) (r z) (s z) * m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ :=
  chain_lower lo hi (ε := fun _ => 0) tendsto_const_nhds fun k =>
    ⟨τ k,ht k,ha k,hb k,hw k,fun n hn => block_cut lo hi (hc k n hn)⟩

end
end Bellman.RightPilot.Arc25.Gap
