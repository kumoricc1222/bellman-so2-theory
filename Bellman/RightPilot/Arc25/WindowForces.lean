import Bellman.RightPilot.Arc25.Gap
import Bellman.RightPilot.Arc25.MeshLimit

open Set Bellman.SO2
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- The three balanced moving sources in the normalized frame. -/
def windowForce (z δ : ℝ) : Fin 3 → ℂ :=
  ![((Gap.t z : ℝ) : ℂ)*u δ, n δ, -(((Gap.t z : ℝ) : ℂ)*u δ+n δ)]

theorem windowForce_balance (z δ : ℝ) : ∑ j, windowForce z δ j = 0 := by
  simp [windowForce, Fin.sum_univ_succ]

theorem windowForce_score {z δ : ℝ} (hz : z < 1) (X Y H : ℂ) :
    (∑ j, dot (windowForce z δ j) (![X,Y,H] j)) = score z δ X Y H / legA z := by
  have ha := (legA_pos hz).ne'
  simp only [windowForce, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, dot_neg, add_dot,
    score, Gap.t, ← Complex.real_smul, smul_dot]
  rw [dot_comm (n δ) Y, dot_comm (u δ) X]
  unfold dot at *
  field_simp
  ring

/-- The cumulative profiles in the same order as `windowForce`. -/
def windowProfile (z : ℝ) (P : ℂ) (r s : ℝ) : Fin 3 → ℝ → ℂ :=
  ![xProfile (Gap.t z) r s, u, qProfile P (Gap.t z) r]

private theorem conj_tangent (x : ℝ) : conj (tangent x) = n x := by
  apply Complex.ext <;> simp [tangent_re,tangent_im,n,u,cis_re,cis_im,
    Complex.mul_re,Complex.mul_im,Real.cos_neg,Real.sin_neg]

private theorem mesh_n (p q : ℝ) (k i : ℕ) :
    meshWeight p q k • u (meshMidpoint p q k i) =
      n (meshAngle p q k i) - n (meshAngle p q k (i+1)) := by
  have h := congrArg (fun w : ℂ => conj w) (meshChord p q k i)
  simp only [map_sub, Complex.real_smul, map_mul, Complex.conj_ofReal,
    conj_tangent] at h
  have hc (x : ℝ) : conj (cis x) = u x := by
    apply Complex.ext <;> simp [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
  rw [hc] at h
  simp only [Complex.real_smul, Complex.ofReal_neg, neg_mul] at h ⊢
  linear_combination h

private theorem mesh_u (p q : ℝ) (k i : ℕ) :
    meshWeight p q k • u (meshMidpoint p q k i) =
      Complex.I * (u (meshAngle p q k (i+1)) - u (meshAngle p q k i)) := by
  rw [mesh_n]
  unfold n
  ring

private theorem mesh_n' (p q : ℝ) (k i : ℕ) :
    meshWeight p q k • n (meshMidpoint p q k i) =
      u (meshAngle p q k (i+1)) - u (meshAngle p q k i) := by
  have h := mesh_u p q k i
  unfold n
  rw [Complex.real_smul] at h ⊢
  have hi : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  calc
    _ = -Complex.I * ((meshWeight p q k : ℂ) * u (meshMidpoint p q k i)) := by ring
    _ = _ := by rw [h]; ring_nf; rw [hi]; ring

private theorem mesh_force_step (z : ℝ) (P : ℂ) (r s p q : ℝ) (k i : ℕ) (j : Fin 3) :
    meshWeight p q k • windowForce z (meshMidpoint p q k i) j =
      windowProfile z P r s j (meshAngle p q k (i+1)) -
        windowProfile z P r s j (meshAngle p q k i) := by
  have hu := mesh_u p q k i
  have hn := mesh_n' p q k i
  rw [Complex.real_smul] at hu hn
  fin_cases j
  · change (meshWeight p q k : ℂ) * ((Gap.t z : ℂ) * u (meshMidpoint p q k i)) =
      xProfile (Gap.t z) r s (meshAngle p q k (i+1)) - xProfile (Gap.t z) r s (meshAngle p q k i)
    unfold xProfile
    rw [show (↑(meshWeight p q k) : ℂ) * (↑(Gap.t z) * u (meshMidpoint p q k i)) =
      ↑(Gap.t z) * (↑(meshWeight p q k) * u (meshMidpoint p q k i)) by ring, hu]
    ring
  · simpa [windowForce, windowProfile, Complex.real_smul] using hn
  · change (meshWeight p q k : ℂ) * -((Gap.t z : ℂ)*u (meshMidpoint p q k i) + n (meshMidpoint p q k i)) =
      qProfile P (Gap.t z) r (meshAngle p q k (i+1)) - qProfile P (Gap.t z) r (meshAngle p q k i)
    unfold qProfile turn
    rw [show (↑(meshWeight p q k) : ℂ) *
      -(↑(Gap.t z) * u (meshMidpoint p q k i) + n (meshMidpoint p q k i)) =
      -↑(Gap.t z) * (↑(meshWeight p q k) * u (meshMidpoint p q k i)) -
        ↑(meshWeight p q k) * n (meshMidpoint p q k i) by ring, hu, hn]
    ring

/-- Exact prefix chord sum, including the empty and full prefixes. -/
theorem windowForce_prefix (z : ℝ) (P : ℂ) (r s p q : ℝ) (k m : ℕ)
    (j : Fin 3) :
    (∑ i ∈ Finset.range m, meshWeight p q k • windowForce z (meshMidpoint p q k i) j) =
      windowProfile z P r s j (meshAngle p q k m) - windowProfile z P r s j p := by
  simp_rw [mesh_force_step z P r s p q k _ j]
  rw [Finset.sum_range_sub (fun i => windowProfile z P r s j (meshAngle p q k i)) m,
    meshAngle_zero]

/-- The same identity for the selected S25 branch. -/
theorem selected_windowForce_prefix (z p q : ℝ) (k m : ℕ) (j : Fin 3) :
    (∑ i ∈ Finset.range m, meshWeight p q k • windowForce z (meshMidpoint p q k i) j) =
      windowProfile z (Gap.P z) (Gap.r z) (Gap.s z) j (meshAngle p q k m) -
        windowProfile z (Gap.P z) (Gap.r z) (Gap.s z) j p :=
  windowForce_prefix z (Gap.P z) (Gap.r z) (Gap.s z) p q k m j

end
end Bellman.RightPilot.Arc25
