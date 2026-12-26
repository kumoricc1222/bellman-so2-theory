import Bellman.RightPilot.Arc25.PhysicalBlock
import Bellman.RightPilot.Arc25.MarkedBlocks
import Bellman.RightPilot.Arc25.MarkAngles

open Set Bellman.SO2
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def frameAngle (z : ℝ) := Real.pi / 2 - S28.theta z

def witnessScale (z : ℝ) : Fin 6 → ℝ :=
  ![1,legB z,1,legA z,legB z,1]

private theorem cut_cis {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    cis (frameAngle z) = (⟨legB z,legA z⟩ : ℂ) := by
  apply Complex.ext <;> simp [frameAngle,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub,S28.theta_cos hz,S28.theta_sin hz]

private theorem frame_cis {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (w : ℂ) :
    frame z w = cis (frameAngle z) * conj w := by
  rw [cut_cis hz]
  rfl

theorem witnessScale_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (i : Fin 6) :
    0 < witnessScale z i := by
  fin_cases i <;> simp [witnessScale,legA_pos hz.2,legB_pos hz.1]

/-- The normalized fixed loads point along the six marked physical rays.
The two shorter rays have their positive scales explicitly recorded. -/
theorem frame_witness_angle {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (i : Fin 6) :
    frame z (witnessDirs z i) =
      witnessScale z i • cis (frameAngle z + markAngle z (atomMark i)) := by
  fin_cases i
  · change frame z 1 = (1:ℝ) • cis (frameAngle z + markAngle z 0)
    rw [markAngle_first,add_zero,one_smul]
    rw [frame_cis hz, map_one, mul_one]
  · change frame z (-vq (legA z) (legB z)) =
        legB z • cis (frameAngle z + markAngle z 8)
    apply Complex.ext <;>
      simp [frame,frameAngle,markAngle,keptIndex,Refined.turn,vq,
        cis_re,cis_im,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,S28.theta_cos hz,S28.theta_sin hz,
        Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
      nlinarith only [legs_sq hz.1.le hz.2.le, congrArg (fun x : ℝ => legB z * x) (legs_sq hz.1.le hz.2.le), congrArg (fun x : ℝ => legA z * x) (legs_sq hz.1.le hz.2.le)]
  · change frame z (-j (legA z) (legB z)) =
        (1:ℝ) • cis (frameAngle z + markAngle z 9)
    apply Complex.ext <;>
      simp [frame,frameAngle,markAngle,keptIndex,Refined.turn,j,
        cis_re,cis_im,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,S28.theta_cos hz,S28.theta_sin hz,
        Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  · change frame z (-qa (legA z) (legB z)) =
        legA z • cis (frameAngle z + markAngle z 13)
    apply Complex.ext <;>
      simp [frame,frameAngle,markAngle,keptIndex,Refined.turn,qa,
        cis_re,cis_im,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,S28.theta_cos hz,S28.theta_sin hz,
        Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
      nlinarith only [legs_sq hz.1.le hz.2.le, congrArg (fun x : ℝ => legB z * x) (legs_sq hz.1.le hz.2.le), congrArg (fun x : ℝ => legA z * x) (legs_sq hz.1.le hz.2.le)]
  · change frame z ⟨0,legB z⟩ = legB z • cis (frameAngle z + markAngle z 16)
    apply Complex.ext <;>
      simp [frame,frameAngle,markAngle,keptIndex,Refined.turn,
        cis_re,cis_im,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,S28.theta_cos hz,S28.theta_sin hz,
        Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
        Real.cos_pi,Real.sin_pi,
        show (3:ℝ)*Real.pi/2 = Real.pi + Real.pi/2 by ring,
        Real.cos_add,Real.sin_add] <;> ring
  · change frame z 1 = (1:ℝ) • cis (frameAngle z + markAngle z 21)
    rw [markAngle_last,one_smul]
    rw [frame_cis hz, map_one, mul_one]
    apply Complex.ext <;>
      simp [frameAngle,cis_re,cis_im,Real.cos_add,Real.sin_add]

private theorem conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  apply Complex.ext <;> simp

private theorem frame_cis_angle {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    frame z (cis t) = cis (frameAngle z - t) := by
  rw [frame_cis hz, conj_cis, sub_eq_add_neg, cis_add]

private theorem normal_cis {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    firstNormal (legA z) (legB z) = cis (Real.pi/2 + S28.theta z) := by
  apply Complex.ext <;>
    simp [firstNormal, Real.cos_add, Real.sin_add, S28.theta_cos hz, S28.theta_sin hz]

private theorem n_cis (δ : ℝ) : n δ = cis (-(Real.pi/2 + δ)) := by
  apply Complex.ext <;>
    simp [n,u,Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im]

/-- Moving loads in physical coordinates have the three marked directions. -/
theorem frame_moving_angle {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (δ : ℝ) (i : Fin 3) :
    frame z ((![u δ,n δ,firstNormal (legA z) (legB z) * u δ] : Fin 3 → ℂ) i) =
      cis (frameAngle z + movingAngle z i δ) := by
  fin_cases i
  · change frame z (u δ) = cis (frameAngle z + (0 + δ))
    rw [u,frame_cis_angle hz,zero_add]
    congr 1
    ring
  · change frame z (n δ) = cis (frameAngle z + (Real.pi/2 + δ))
    rw [n_cis,frame_cis_angle hz]
    congr 1
    ring
  · change frame z (firstNormal (legA z) (legB z) * u δ) =
        cis (frameAngle z + ((3*Real.pi/2-S28.theta z) + δ))
    rw [normal_cis hz,u,← cis_add,frame_cis_angle hz]
    rw [show frameAngle z + ((3*Real.pi/2-S28.theta z) + δ) =
      (frameAngle z - (Real.pi/2 + S28.theta z + -δ)) + 2*Real.pi by ring,
      cis_periodic]

private theorem maxAt_of_ray {z c : ℝ} {K : Set ℂ} {v w : ℂ} {t : ℝ}
    (hc : 0 < c) (he : frame z v = c • cis t)
    (hw : physical z w ∈ K ∧ ∀ y ∈ K, dot (cis t) y ≤ dot (cis t) (physical z w)) :
    MaxAt z K v w := by
  refine ⟨hw.1,?_⟩
  intro y hy
  rw [he,smul_dot,smul_dot]
  exact mul_le_mul_of_nonneg_left (hw.2 y hy) hc.le

/-- The actual marked and moving maximizers give the normalized support
witnesses used by the physical block bound. No ordering is assumed here. -/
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
end Bellman.RightPilot.Arc25.Gap


