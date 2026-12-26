import Bellman.RightPilot.Arc25.SupportChain

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def atomPos : Fin 6 → ℕ := ![1,9,10,14,17,22]

def gapPos (d : Fin 2) (j : Fin 3) : ℕ := (![1,6,15] j : ℕ) + d.val

def takeCount (k : ℕ) (i : Fin 23) (m g : ℕ) : ℕ :=
  if g < i.val then k+1 else if g = i.val then m else 0

def before (k : ℕ) (i : Fin 23) (m : ℕ) : Finset (MeshSource 6 2 k) := by
  classical
  exact Finset.univ.filter fun t => match t with
    | .inl a => atomPos a ≤ i.val
    | .inr (d,n,j) => n.val < takeCount k i m (gapPos d j)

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

theorem sum_before {z : ℝ} (_lo : 237/1000 ≤ z) (_hi : z ≤ 119/500)
    (k : ℕ) (i : Fin 23) (m : ℕ) (hm : m ≤ k+1) :
    (∑ t ∈ before k i m, loads z k t) =
      (∑ a : Fin 6, if atomPos a ≤ i.val then atoms z a else 0) +
        ∑ d : Fin 2, ∑ j : Fin 3,
          (windowProfile z (P z) (r z) (s z) j
              (meshAngle (starts z d) (ends z d) k (takeCount k i m (gapPos d j))) -
            windowProfile z (P z) (r z) (s z) j (starts z d)) := by
  classical
  have ht (g : ℕ) : takeCount k i m g ≤ k+1 := by
    unfold takeCount
    split_ifs <;> omega
  unfold before
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [loads,windowLoad]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ n : Fin (k+1), if n.val < takeCount k i m (gapPos d j) then
    meshWeight (starts z d) (ends z d) k • windowForce z
      (meshMidpoint (starts z d) (ends z d) k n.val) j else 0) = _
  rw [sum_fin_take (k+1) _ (ht _) (fun n =>
    meshWeight (starts z d) (ends z d) k • windowForce z
      (meshMidpoint (starts z d) (ends z d) k n) j)]
  exact selected_windowForce_prefix z (starts z d) (ends z d) k _ j

end
end Bellman.RightPilot.Arc25.Gap
