import Bellman.Triangle.Certified
open Set Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

def AtomicAt (M : ℝ) (xs : List ℂ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → ℂ), xs = (List.range (n+1)).map x ∧
    ∃ (k : ℕ) (q : Fin k → ℂ) (mass : Fin k → ℝ) (visit : Fin k → Fin 3 → ℕ),
    (∀ i, ‖q i‖ = 1) ∧ (∀ i, 0 ≤ mass i) ∧ M ≤ ∑ i, mass i ∧
    (∀ i j, visit i j ≤ n) ∧
    (∀ i j, dot (T.source (q i) j) (x (visit i j)) =
      support (nodes xs) (T.source (q i) j)) ∧
    ∀ t < n, ‖∑ a ∈ (Finset.univ : Finset (Fin k × Fin 3)).filter
      (fun a => visit a.1 a.2 ≤ t), mass a.1 • T.source (q a.1) a.2‖ ≤ 1

theorem atomic_work {M : ℝ} {xs : List ℂ} (ha : T.AtomicAt M xs) :
    M*T.m (nodes xs) ≤ chainLength xs := by
  obtain ⟨n,x,hx,k,q,mass,visit,hq,hn,hm,hv,hs,hp⟩ := ha
  have e : (nodes xs).Nonempty := by
    refine ⟨x 0,?_⟩
    rw [hx]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  have eq (r : ℂ) (j : Fin 3) : T.source r j = r * T.source 1 j := by
    fin_cases j <;> simp [source]
  have b (i : Fin k) : T.m (nodes xs) ≤ ∑ j, support (nodes xs) (T.source (q i) j) := by
    rw [sum_support]
    exact (T.le_m (compact_nodes xs) e _).mp le_rfl _ (hq i)
  have a := finite_direction_bound x n q (T.source 1) mass visit
    (fun i j => support (nodes xs) (T.source (q i) j)) (T.sum_source 1) hn hv
    (fun i j => by rw [← eq]; exact hs i j) _ b (by simp_rw [← eq]; exact hp)
  rw [← chainLength_range_map,← hx] at a
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hm (T.nonneg (compact_nodes xs) e)).trans a

theorem atomic_lower {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs → T.AtomicAt M xs) :
    T.R*M ≤ T.E :=
  T.lower_E hm (fun xs f s => T.atomic_work (ha xs f s))

end Bellman.General.Forest
