import Bellman.RightPilot.Arc25.SupportWitness
import Bellman.RightPilot.Arc25.CyclicPrefix

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- A point in the physical set attaining the indicated framed direction. -/
def MaxAt (z : ℝ) (K : Set ℂ) (v w : ℂ) : Prop :=
  physical z w ∈ K ∧ ∀ y ∈ K, dot (frame z v) y ≤ dot (frame z v) (physical z w)

/-- The fixed and moving support visits, with no assumption on their order. -/
structure SupportsVisits (z : ℝ) (K : Set ℂ) (x : ℕ → ℂ) (k : ℕ) (τ : Visit k) : Prop where
  fixed : SupportWitness z K (fun i => x (τ (.inl i)))
  moving : ∀ d i,
    MaxAt z K (u (phase z k d i)) (x (τ (.inr (d,i,0)))) ∧
    MaxAt z K (n (phase z k d i)) (x (τ (.inr (d,i,1)))) ∧
    MaxAt z K (firstNormal (legA z) (legB z) * u (phase z k d i))
      (x (τ (.inr (d,i,2))))

/-- The physical length of a finite chain with the certified block order.
The chain coordinates are normalized, and `physical` restores the scale. -/
theorem physical_of_cuts {z m : ℝ} {K : Set ℂ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (pos : AtomSigns z)
    (hK : Bornology.IsBounded K)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v)
    {N : ℕ} {x : ℕ → ℂ} (τ : ∀ k, Visit k) (ht : ∀ k t, τ k t ≤ N)
    (hs : ∀ k, SupportsVisits z K x k (τ k))
    (hc : ∀ k n, n < N → ‖cutPrefix (loads z k) (τ k) n‖ ≤ 1) :
    mass z (P z) (r z) (s z) * m ≤
      ∑ j ∈ Finset.range N, ‖physical z (x (j+1)) - physical z (x j)‖ := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  have ha (k : ℕ) := atomic_bounds_of_support hz hK (hs k).fixed hl
  have hw (k : ℕ) (d : Fin 2) (i : Fin (k+1)) :
      m / S28.radius z ≤ score z (phase z k d i)
        (x (τ k (.inr (d,i,0)))) (x (τ k (.inr (d,i,1)))) (x (τ k (.inr (d,i,2)))) :=
    score_of_support hz hl ((hs k).moving d i).1.1 ((hs k).moving d i).2.1.1
      ((hs k).moving d i).2.2.1 ((hs k).moving d i).1.2
      ((hs k).moving d i).2.1.2 ((hs k).moving d i).2.2.2
  have h := chain_of_cuts lo hi pos (ε := fun _ => 0) tendsto_const_nhds τ ht
    (fun k => (ha k).1) (fun k => (ha k).2) hw
    (fun k n hn => by simpa only [add_zero] using hc k n hn)
  have h' := mul_le_mul_of_nonneg_left h hr.le
  have he : S28.radius z * (mass z (P z) (r z) (s z) * (m / S28.radius z)) =
      mass z (P z) (r z) (s z) * m := by field_simp
  rw [he, Finset.mul_sum] at h'
  simpa only [physical_sub, norm_physical hz'] using h'

theorem physical_block_lower {z m : ℝ} {K : Set ℂ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (hK : Bornology.IsBounded K)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v)
    {N : ℕ} {x : ℕ → ℂ} (τ : ∀ k, Visit k) (ht : ∀ k t, τ k t ≤ N)
    (hs : ∀ k, SupportsVisits z K x k (τ k))
    (hc : ∀ k n, n < N → BlockAt (τ k) n) :
    mass z (P z) (r z) (s z) * m ≤
      ∑ j ∈ Finset.range N, ‖physical z (x (j+1)) - physical z (x j)‖ := by
  apply physical_of_cuts (by linarith only [lo]) hi (shared_signs lo hi) hK hl τ ht hs
  intro k n hn
  simpa only [add_zero] using cut_bound lo hi (block_cut lo hi (hc k n hn))

end
end Bellman.RightPilot.Arc25.Gap
