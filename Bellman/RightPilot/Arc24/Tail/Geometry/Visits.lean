import Bellman.RightPilot.Arc24.Tail.Window
import Bellman.RightPilot.Arc25.PhysicalDirections

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Arc25.Gap
noncomputable section

/-- Actual fixed and moving support visits for the split S24 window. -/
structure SupportsVisits (z : ℝ) (K : Set ℂ) (x : ℕ → ℂ) (k : ℕ) (τ : Visit k) : Prop where
  fixed : SupportWitness z K (fun i => x (τ (.inl i)))
  moving : ∀ d i,
    MaxAt z K (u (phase z k d i)) (x (τ (.inr (d,i,0)))) ∧
    MaxAt z K (n (phase z k d i)) (x (τ (.inr (d,i,1)))) ∧
    MaxAt z K (firstNormal (legA z) (legB z) * u (phase z k d i))
      (x (τ (.inr (d,i,2))))

open private maxAt_of_ray from Bellman.RightPilot.Arc25.PhysicalDirections in
theorem supportsVisits_of_marked_max {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    {K : Set ℂ} {x : ℕ → ℂ} {k : ℕ} {τ : Visit k} {σ : Fin 22 → ℕ}
    (ha : ∀ a, τ (.inl a) = σ (atomMark a))
    (hf : ∀ i, physical z (x (σ i)) ∈ K ∧ ∀ y ∈ K,
      dot (cis (frameAngle z + markAngle z i)) y ≤
        dot (cis (frameAngle z + markAngle z i)) (physical z (x (σ i))))
    (hm : ∀ d i h, physical z (x (τ (.inr (d,i,h)))) ∈ K ∧ ∀ y ∈ K,
      dot (cis (frameAngle z + movingAngle z h (phase z k d i))) y ≤
        dot (cis (frameAngle z + movingAngle z h (phase z k d i)))
          (physical z (x (τ (.inr (d,i,h)))))) : SupportsVisits z K x k τ := by
  have hf' (a : Fin 6) : MaxAt z K (witnessDirs z a) (x (τ (.inl a))) := by
    rw [ha]
    exact maxAt_of_ray (witnessScale_pos hz a) (frame_witness_angle hz a) (hf (atomMark a))
  have hm' (d : Fin 2) (i : Fin (k+1)) (h : Fin 3) :
      MaxAt z K ((![u (phase z k d i),n (phase z k d i),
        firstNormal (legA z) (legB z) * u (phase z k d i)] : Fin 3 → ℂ) h)
        (x (τ (.inr (d,i,h)))) :=
    maxAt_of_ray (by norm_num : (0:ℝ) < 1)
      (by simpa only [one_smul] using frame_moving_angle hz (phase z k d i) h)
      (hm d i h)
  exact ⟨⟨fun a => (hf' a).1, fun a => (hf' a).2⟩,
    fun d i => ⟨hm' d i 0,hm' d i 1,hm' d i 2⟩⟩

end
end Bellman.RightPilot.Arc24.Tail
