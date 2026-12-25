import Bellman.SO2.Model
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The coordinate model and mathlib's matrix definition of SO(2) agree. -/

namespace Bellman.SO2

abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

def rotationMatrix (r : ℂ) : PlaneMatrix :=
  !![r.re, -r.im; r.im, r.re]

def matrixAct (M : PlaneMatrix) (p : ℂ) : ℂ :=
  ⟨M 0 0 * p.re + M 0 1 * p.im, M 1 0 * p.re + M 1 1 * p.im⟩

theorem matrixAct_rotationMatrix (r p : ℂ) : matrixAct (rotationMatrix r) p = r * p := by
  apply Complex.ext <;> simp [matrixAct, rotationMatrix, Complex.mul_re, Complex.mul_im] <;> ring

theorem rotationMatrix_mem_SO (r : ℂ) (hr : ‖r‖ = 1) :
    rotationMatrix r ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have hc : r.re * r.re + r.im * r.im = 1 := by
    have h := Complex.sq_norm r
    rw [hr, Complex.normSq_apply] at h
    linarith only [h]
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, rotationMatrix,
        Matrix.one_apply] <;> nlinarith only [hc]
  · rw [Matrix.det_fin_two]
    simp [rotationMatrix]
    nlinarith only [hc]

theorem exists_rotationMatrix_of_SO {M : PlaneMatrix}
    (h : M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ rotationMatrix r = M := by
  obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp h
  have horth := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp ho
  let a := M 0 0
  let b := M 1 0
  let c := M 0 1
  let d := M 1 1
  have hcol : a * a + b * b = 1 := by
    have h00 := congrArg (fun A : PlaneMatrix => A 0 0) horth
    simpa [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] using h00
  have hcross : a * c + b * d = 0 := by
    have h01 := congrArg (fun A : PlaneMatrix => A 0 1) horth
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] using h01
  have hdet : a * d - c * b = 1 := by simpa only [Matrix.det_fin_two] using hd
  have hc : c = -b := by linear_combination a * hcross - b * hdet - c * hcol
  have hd' : d = a := by linear_combination a * hdet + b * hcross - d * hcol
  let r : ℂ := ⟨a, b⟩
  refine ⟨r, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a * a + b * b = 1 ^ 2
    linarith only [hcol]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · change -b = c
      exact hc.symm
    · rfl
    · change a = d
      exact hd'.symm

theorem escapes_iff_matrix_poses (a b : ℝ) (K : Set ℂ) :
    Escapes a b K ↔
      ∀ M : PlaneMatrix, M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ → ∀ t : ℂ,
        ∃ p ∈ K, p ∉ (fun q => matrixAct M q + t) '' triangleInterior a b := by
  constructor
  · intro h M hM t
    obtain ⟨r, hr, rfl⟩ := exists_rotationMatrix_of_SO hM
    simpa only [matrixAct_rotationMatrix] using h r hr t
  · intro h r hr t
    simpa only [matrixAct_rotationMatrix] using h (rotationMatrix r) (rotationMatrix_mem_SO r hr) t

end Bellman.SO2
