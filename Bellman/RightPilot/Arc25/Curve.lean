import Bellman.SO2.S28.Geometry

/-! The manuscript uses the orthonormal frame N=(b,a), X₀=(a,-b)
and divides coordinates by R=ab. Its determinant is negative. We apply
complex conjugation exactly once, as a change of coordinates on the path.
The allowed placements in the physical plane are still direct isometries. -/

open Set Bellman.SO2
open scoped ENNReal ComplexConjugate
namespace Bellman.RightPilot.Arc25
noncomputable section

def frame (z : ℝ) (w : ℂ) : ℂ := (⟨legB z,legA z⟩ : ℂ) * conj w
def physical (z : ℝ) (w : ℂ) : ℂ := S28.radius z • frame z w
def u (δ : ℝ) := cis (-δ)
def n (δ : ℝ) := -Complex.I * u δ
def onArc (C : ℂ) (ρ δ : ℝ) := C + ρ • n δ

theorem frame_coordinates (z : ℝ) (w : ℂ) :
    frame z w = w.re • (⟨legB z,legA z⟩ : ℂ) + w.im • (⟨legA z,-legB z⟩ : ℂ) := by
  apply Complex.ext <;> simp [frame,Complex.mul_re,Complex.mul_im] <;> ring

theorem norm_frame {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (w : ℂ) : ‖frame z w‖ = ‖w‖ := by
  have h : ‖(⟨legB z,legA z⟩ : ℂ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp
    nlinarith only [legs_sq hz.1 hz.2]
  rw [frame,norm_mul,h,one_mul, Complex.norm_conj]

theorem physical_sub (z : ℝ) (x y : ℂ) :
    physical z x - physical z y = physical z (x-y) := by
  simp only [physical,frame,map_sub,mul_sub,smul_sub]

theorem radius_nonneg (z : ℝ) : 0 ≤ S28.radius z :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem norm_physical {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (w : ℂ) :
    ‖physical z w‖ = S28.radius z * ‖w‖ := by
  rw [physical,norm_smul,Real.norm_of_nonneg (radius_nonneg z),norm_frame hz]

def radial (z ρ : ℝ) := physical z (ρ • (-Complex.I))

theorem arc_formula (z : ℝ) (C : ℂ) (ρ δ : ℝ) :
    physical z (onArc C ρ δ) = arcAt (physical z C) (radial z ρ) δ := by
  have hu : conj (u δ) = cis δ := by apply Complex.ext <;> simp [u]
  unfold onArc radial physical frame arcAt n
  rw [map_add,Complex.real_smul,Complex.real_smul,map_mul,map_mul,hu]
  simp only [Complex.real_smul,map_mul]
  ring

/-- Four segments and one arc. The arc parameter decreases from r to s. -/
def path (z : ℝ) (P B C D : ℂ) (ρ r s : ℝ) : Path 0 (physical z D) :=
  let O := physical z C
  let v := radial z ρ
  (segmentPath 0 (physical z P)).trans
    ((segmentPath (physical z P) (physical z B)).trans
      ((segmentPath (physical z B) (arcAt O v r)).trans
        ((arcPath O v s r).symm.trans (segmentPath (arcAt O v s) (physical z D)))))

def len (P B C D : ℂ) (ρ r s : ℝ) :=
  ‖P‖ + ‖B-P‖ + ‖onArc C ρ r-B‖ + ρ*(r-s) + ‖D-onArc C ρ s‖

theorem path_length {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (P B C D : ℂ)
    {ρ r s : ℝ} (hρ : 0 ≤ ρ) (hs : s ≤ r) :
    length (path z P B C D ρ r s).toContinuousMap =
      ENNReal.ofReal (S28.radius z * len P B C D ρ r s) := by
  have hv : ‖radial z ρ‖ = S28.radius z * ρ := by
    rw [radial, norm_physical hz, norm_smul, Real.norm_of_nonneg hρ, norm_neg,
      Complex.norm_I, mul_one]
  have hR := radius_nonneg z
  have hd := sub_nonneg.mpr hs
  simp only [path,length_path_trans,length_segmentPath,length_path_symm,length_arcPath _ _ hs,
    sub_zero,← arc_formula,physical_sub,norm_physical hz,hv]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  congr 1
  unfold len
  ring

def witnesses (P B C D : ℂ) (ρ r s : ℝ) : Set ℂ :=
  {0,P,B,D} ∪ onArc C ρ '' Icc s r

theorem visited {z : ℝ} {P B C D x : ℂ} {ρ r s : ℝ}
    (hx : x ∈ witnesses P B C D ρ r s) : physical z x ∈ range (path z P B C D ρ r s) := by
  simp only [path,Path.trans_range,Path.symm_range]
  rcases hx with h | ⟨t,ht,rfl⟩
  · simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [show physical z 0 = 0 by simp [physical,frame]]
      exact Or.inl ⟨0,Path.source _⟩
    · exact Or.inl ⟨1,Path.target _⟩
    · exact Or.inr (Or.inl ⟨1,Path.target _⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1,Path.target _⟩)))
  · rw [arc_formula]
    exact Or.inr (Or.inr (Or.inr (Or.inl (S28.arc_mem_path ht))))

end
end Bellman.RightPilot.Arc25