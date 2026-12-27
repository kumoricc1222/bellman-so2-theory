import Bellman.RightPilot.Arc25.Curve

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc24
open Arc25
noncomputable section

/-- Five straight segments and the arc from angle `r` down to `s`.
The inputs are in the normalized frame. The path lies in the physical plane. -/
def path (z : ℝ) (P Q B C D : ℂ) (ρ r s : ℝ) : Path 0 (physical z D) :=
  let O := physical z C
  let v := radial z ρ
  (segmentPath 0 (physical z P)).trans
    ((segmentPath (physical z P) (physical z Q)).trans
      ((segmentPath (physical z Q) (physical z B)).trans
        ((segmentPath (physical z B) (arcAt O v r)).trans
          ((arcPath O v s r).symm.trans (segmentPath (arcAt O v s) (physical z D))))))

def len (P Q B C D : ℂ) (ρ r s : ℝ) : ℝ :=
  ‖P‖ + ‖Q-P‖ + ‖B-Q‖ + ‖onArc C ρ r-B‖ + ρ*(r-s) + ‖D-onArc C ρ s‖

/-- The exact variation, with no assumptions on contacts or escape. -/
theorem path_length {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (P Q B C D : ℂ)
    {ρ r s : ℝ} (hρ : 0 ≤ ρ) (hs : s ≤ r) :
    length (path z P Q B C D ρ r s).toContinuousMap =
      ENNReal.ofReal (S28.radius z * len P Q B C D ρ r s) := by
  have hv : ‖radial z ρ‖ = S28.radius z * ρ := by
    rw [radial, norm_physical hz, norm_smul, Real.norm_of_nonneg hρ, norm_neg,
      Complex.norm_I, mul_one]
  have hR := radius_nonneg z
  have hd := sub_nonneg.mpr hs
  simp only [path, length_path_trans, length_segmentPath, length_path_symm,
    length_arcPath _ _ hs, sub_zero, ← arc_formula, physical_sub, norm_physical hz, hv]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  congr 1
  unfold len
  ring

theorem rectifiable {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (P Q B C D : ℂ)
    {ρ r s : ℝ} (hρ : 0 ≤ ρ) (hs : s ≤ r) :
    Rectifiable (path z P Q B C D ρ r s).toContinuousMap := by
  rw [Rectifiable, path_length hz P Q B C D hρ hs]
  exact ENNReal.ofReal_ne_top

/-- The same formula in terms of total variation on the unit interval. -/
theorem path_variation {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (P Q B C D : ℂ)
    {ρ r s : ℝ} (hρ : 0 ≤ ρ) (hs : s ≤ r) :
    eVariationOn ((path z P Q B C D ρ r s).toContinuousMap : unitInterval → ℂ) univ =
      ENNReal.ofReal (S28.radius z * len P Q B C D ρ r s) :=
  path_length hz P Q B C D hρ hs

def witnesses (P Q B C D : ℂ) (ρ r s : ℝ) : Set ℂ :=
  {0,P,Q,B,D} ∪ onArc C ρ '' Icc s r

/-- All vertices and every point of the arc are visited. -/
theorem visited {z : ℝ} {P Q B C D x : ℂ} {ρ r s : ℝ}
    (hx : x ∈ witnesses P Q B C D ρ r s) :
    physical z x ∈ range (path z P Q B C D ρ r s) := by
  simp only [path, Path.trans_range, Path.symm_range]
  rcases hx with h | ⟨t,ht,rfl⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [show physical z 0 = 0 by simp [physical,frame]]
      exact Or.inl ⟨0,Path.source _⟩
    · exact Or.inl ⟨1,Path.target _⟩
    · exact Or.inr (Or.inl ⟨1,Path.target _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨1,Path.target _⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1,Path.target _⟩))))
  · rw [arc_formula]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (S28.arc_mem_path ht)))))

end
end Bellman.RightPilot.Arc24
