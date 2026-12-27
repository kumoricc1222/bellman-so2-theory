import Bellman.RightPilot.Arc24.Tail.Chain
import Bellman.RightPilot.Arc24.Tail.Geometry.Visits
import Bellman.RightPilot.Arc25.PhysicalBlock

open Set Filter Bellman.SO2
open scoped Topology
namespace Bellman.RightPilot.Arc24.Tail
open Arc25

theorem physical_of_cuts {z m : ℝ} {K : Set ℂ} (hj : z ∈ Joined.interval)
    (hK : Bornology.IsBounded K)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v)
    {N : ℕ} {x : ℕ → ℂ} (τ : ∀ k, Gap.Visit k) (ht : ∀ k t, τ k t ≤ N)
    (hs : ∀ k, SupportsVisits z K x k (τ k))
    (hc : ∀ k n, n < N → ‖cutPrefix (loads z k) (τ k) n‖ ≤ 1) :
    Joined.mass z * m ≤
      ∑ j ∈ Finset.range N, ‖physical z (x (j+1)) - physical z (x j)‖ := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨(Joined.ranges hj).1.1,
    (Joined.ranges hj).1.2.trans (by norm_num)⟩
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  have ha (k : ℕ) := Gap.atomic_bounds_of_support hz hK (hs k).fixed hl
  have hw (k : ℕ) (d : Fin 2) (i : Fin (k+1)) :
      m / S28.radius z ≤ score z (phase z k d i)
        (x (τ k (.inr (d,i,0)))) (x (τ k (.inr (d,i,1)))) (x (τ k (.inr (d,i,2)))) :=
    Gap.score_of_support hz hl ((hs k).moving d i).1.1 ((hs k).moving d i).2.1.1
      ((hs k).moving d i).2.2.1 ((hs k).moving d i).1.2
      ((hs k).moving d i).2.1.2 ((hs k).moving d i).2.2.2
  have h := chain_of_cuts hj (ε := fun _ => 0) tendsto_const_nhds τ ht
    (fun k => (ha k).1) (fun k => (ha k).2) hw
    (fun k n hn => by simpa only [add_zero] using hc k n hn)
  have h' := mul_le_mul_of_nonneg_left h hr.le
  have he : S28.radius z * (Joined.mass z * (m / S28.radius z)) =
      Joined.mass z * m := by field_simp
  rw [he, Finset.mul_sum] at h'
  simpa only [physical_sub, norm_physical hz'] using h'

end Bellman.RightPilot.Arc24.Tail
