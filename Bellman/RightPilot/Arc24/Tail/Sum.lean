import Bellman.RightPilot.Arc24.Tail.Trace
import Bellman.RightPilot.Arc24.Tail.Loads
import Bellman.RightPilot.Arc24.Tail.Chord
import Bellman.RightPilot.Arc25.CyclicPrefix

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Bellman.RightPilot.Arc25
noncomputable section

private theorem sum_fin_take (N M : ℕ) (h : M ≤ N) (f : ℕ → ℂ) :
    (∑ n : Fin N, if n.val < M then f n.val else 0) = ∑ n ∈ Finset.range M, f n := by
  change (∑ n : Fin N, (fun n : ℕ => if n < M then f n else 0) n.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < M then f n else 0)]
  rw [← Finset.sum_filter]
  have he : (Finset.range N).filter (fun n => n < M) = Finset.range M := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]

private theorem node_mem {p q : ℝ} (hpq : p ≤ q) {m k : ℕ} (hm : m ≤ k+1) :
    meshAngle p q k m ∈ Icc p q := by
  have h := meshAngle_mono hpq k
  exact ⟨by simpa only [meshAngle_zero] using h (Nat.zero_le m),
    by simpa only [meshAngle_last] using h hm⟩



theorem sum_before {z : ℝ} (k : ℕ) (i : Fin 23) (m : ℕ) (hm : m ≤ k+1) :
    (∑ t ∈ Gap.before k i m, loads z k t) =
      (∑ a : Fin 6, if Gap.atomPos a ≤ i.val then atoms z a else 0) +
        ∑ d : Fin 2, ∑ j : Fin 3,
          (profile z j (meshAngle (starts z d) (ends z d) k
              (Gap.takeCount k i m (Gap.gapPos d j))) - profile z j (starts z d)) := by
  classical
  have ht (g : ℕ) : Gap.takeCount k i m g ≤ k+1 := by
    unfold Gap.takeCount
    split_ifs <;> omega
  unfold Gap.before
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [loads,windowLoad]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ n : Fin (k+1), if n.val < Gap.takeCount k i m (Gap.gapPos d j) then
    meshWeight (starts z d) (ends z d) k • windowForce z
      (meshMidpoint (starts z d) (ends z d) k n.val) j else 0) = _
  rw [sum_fin_take (k+1) _ (ht _) (fun n =>
    meshWeight (starts z d) (ends z d) k • windowForce z
      (meshMidpoint (starts z d) (ends z d) k n) j)]
  exact windowForce_prefix z (Frame.U (Joined.χ z)) (Joined.r z) (Joined.s z)
    (starts z d) (ends z d) k _ j

private theorem cut_mesh (z : ℝ) (k : ℕ) (i : Fin 23) (m : ℕ) (d : Fin 2) (g : ℕ) :
    meshAngle (starts z d) (ends z d) k (Gap.takeCount k i m g) =
      Gap.cutAngle (starts z d) (ends z d)
        (![meshAngle (Joined.s z) gamma25 k m, meshAngle gamma25 (Joined.r z) k m] d)
        g i.val := by
  unfold Gap.takeCount Gap.cutAngle
  split_ifs
  · exact meshAngle_last _ _ _
  · fin_cases d <;> rfl
  · exact meshAngle_zero _ _ _

private theorem trace_enclosed {z l h : ℝ} (hs : Joined.s z ≤ Joined.r z)
    (hl : l ∈ Icc (Joined.s z) (Joined.r z))
    (hh : h ∈ Icc (Joined.s z) (Joined.r z)) (i : Fin 23) :
    Encloses z i (Gap.traceAt (profile z) (Joined.s z) (Joined.r z) l h
      (afterQ z) (Frame.V z (Joined.χ z) (Joined.r z)) (beforeF z) i.val) := by
  have hp (δ : ℝ) : profile z 2 δ = NormalDisk.normal z (Joined.χ z) (Joined.r z) δ := by
    simp only [profile, windowProfile, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      qProfile, NormalDisk.normal, direction, Frame.unit_U, inv_one, one_smul, t, Gap.t]
  have hs' : Joined.s z ∈ Icc (Joined.s z) (Joined.r z) := ⟨le_rfl,hs⟩
  have hr' : Joined.r z ∈ Icc (Joined.s z) (Joined.r z) := ⟨hs,le_rfl⟩
  unfold Encloses Gap.traceAt
  split_ifs
  · rfl
  · exact ⟨l,hl,Or.inl rfl⟩
  · exact ⟨h,hh,Or.inl rfl⟩
  · exact ⟨Joined.s z,hs',Or.inr rfl⟩
  · exact ⟨l,hl,Or.inr rfl⟩
  · exact ⟨h,hh,Or.inr rfl⟩
  · exact ⟨Joined.r z,hr',Or.inr rfl⟩
  · rfl
  · rfl
  · exact Or.inr ⟨Joined.s z,hs',(hp _)⟩
  · exact Or.inr ⟨l,hl,(hp _)⟩
  · exact Or.inr ⟨h,hh,(hp _)⟩
  · exact Or.inl rfl

/-- Prefix enclosure also allows two distinct cuts in a single gap. -/
theorem before_enclosed {z : ℝ} (hz : z ∈ Joined.interval)
    (k : ℕ) (i : Fin 23) (m : ℕ) (hm : m ≤ k+1) :
    Encloses z i (∑ t ∈ Gap.before k i m, loads z k t) := by
  have hw := window hz
  have hl := node_mem hw.2.1.le hm
  have hh := node_mem hw.2.2.le hm
  obtain ⟨h0,h1,h2,h3,h4,h5,hx⟩ := trace_atoms hz
  rw [sum_before k i m hm]
  simp_rw [cut_mesh]
  have he := Gap.trace_eval (profile z) (Joined.s z) gamma25 (Joined.r z)
    (meshAngle (Joined.s z) gamma25 k m) (meshAngle gamma25 (Joined.r z) k m)
    (afterQ z) (Frame.V z (Joined.χ z) (Joined.r z)) (beforeF z)
    (atoms z) h0 h1 h2 h3 h4 h5 hx i
  refine (congrArg (Encloses z i) he).mpr ?_
  exact trace_enclosed (hw.2.1.trans hw.2.2).le
    ⟨hl.1,hl.2.trans hw.2.2.le⟩ ⟨hw.2.1.le.trans hh.1,hh.2⟩ i


end
end Bellman.RightPilot.Arc24.Tail
