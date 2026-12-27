import Bellman.RightPilot.Arc24.Support

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25

/-- Fixed-angle witnesses for the split-corner path. The atom at `Q`
replaces `P` at the seam, while the arc is centered relative to `P`. -/
structure Margins (z : ℝ) (P Q B D : ℂ) : Prop where
  left : 1 ≤ score z (-21/20) 0 D B ∧ 1 ≤ score z (-21/20) 0 D P
  entry : 1 ≤ score z (-21/100) 0 D P ∧ 1 ≤ score z (-21/100) D D P
  exit : 1 ≤ score z (13/50) D B P ∧ 1 ≤ score z (13/50) D B 0
  right : 1 ≤ score z (7/5) D B 0 ∧ 1 ≤ score z (7/5) B Q 0
  back : 1 ≤ score z (74/25) B Q D ∧ 1 ≤ score z (74/25) Q 0 D
  last : 1 ≤ score z (39/10) Q 0 D ∧ 1 ≤ score z (39/10) 0 0 B

theorem all_angles {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {P Q B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts24 z P Q B C D ρ r s) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1)
    (h : Margins z P Q B D) : ∀ δ, Covers z (witnesses P Q B C D ρ r s) δ := by
  let T := witnesses P Q B C D ρ r s
  have O : (0:ℂ) ∈ T := Or.inl (by simp)
  have p : P ∈ T := Or.inl (by simp)
  have q : Q ∈ T := Or.inl (by simp)
  have b : B ∈ T := Or.inl (by simp)
  have d : D ∈ T := Or.inl (by simp)
  have hp := Real.pi_gt_three
  have hc : seam z ∈ Ioo (Real.pi/2) Real.pi := by
    obtain ⟨a,k⟩ := S28.theta_mem hz
    unfold seam
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := c.closure
  obtain ⟨ha,hb⟩ := c.other hz
  apply full_turn
  rintro δ ⟨l,t⟩
  change Covers z T δ
  rcases le_total δ (-21/20) with a | a
  · exact segment O d b hl.ge h.left.1 (by linarith only [hp]) l a
  rcases le_total δ (-21/100) with e | e
  · exact segment O d p h.left.2 h.entry.1 (by linarith only [hp]) a e
  rcases le_total δ s with f | f
  · exact segment d d p h.entry.2 (c.touch hz.2 c.touchD).ge
      (by linarith only [hsr,hr,hp]) e f
  rcases le_total δ r with g | g
  · refine ⟨D,d,onArc C ρ δ,Or.inr ⟨δ,⟨f,g⟩,rfl⟩,P,p,?_⟩
    rw [c.center,c.radius,arc_score hz.2]
  rcases le_total δ (13/50) with i | i
  · exact segment d b p (c.touch hz.2 c.touchB).ge h.exit.1
      (by linarith only [hs,hsr,hp]) g i
  rcases le_total δ (7/5) with k | k
  · exact segment d b O h.exit.2 h.right.1 (by linarith only [hp]) i k
  rcases le_total δ (seam z) with m | m
  · exact segment b q O h.right.2 ha.ge (by linarith only [hc.2]) k m
  rcases le_total δ (74/25) with v | v
  · exact segment b q d hb.ge h.back.1 (by linarith only [hp,hc.1]) m v
  rcases le_total δ (39/10) with w | w
  · exact segment q O d h.back.2 h.last.1 (by linarith only [hp]) v w
  · exact segment O O b h.last.2 hu.ge (by linarith only [Real.pi_lt_four]) w t

theorem escapes {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {P Q B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts24 z P Q B C D ρ r s) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1)
    (h : Margins z P Q B D) : EscapesAt z (path z P Q B C D ρ r s).toContinuousMap :=
  escapes_of_cover hz (all_angles hz c hs hsr hr h)

end Bellman.RightPilot.Arc24
