import Bellman.SO2.S28.AForceIdentity
import Bellman.SO2.ArcMesh

/-! Algebra of the three clean cuts. All sums allow repeated visits and
arbitrary simultaneous selections of the individual directions. -/

namespace Bellman.SO2.S28

open Set

variable {ι : Type*} [Fintype ι]

noncomputable def chosen (u : ι → ℝ) (t : ι → ℝ) (d : ℂ) : ℂ :=
  ∑ i, u i • (cis (t i)*d)

theorem chosen_sub (u v t : ι → ℝ) (d : ℂ) :
    chosen (fun i => u i-v i) t d = chosen u t d - chosen v t d := by
  simp [chosen,sub_smul,Finset.sum_sub_distrib]

theorem chosen_add (u v t : ι → ℝ) (d : ℂ) :
    chosen (fun i => u i+v i) t d = chosen u t d + chosen v t d := by
  simp [chosen,add_smul,Finset.sum_add_distrib]

theorem chosen_dir_sub (u t : ι → ℝ) (A B : ℂ) :
    chosen u t (A-B) = chosen u t A - chosen u t B := by
  simp [chosen,mul_sub,smul_sub,Finset.sum_sub_distrib]

theorem chosen_dir_one (u t : ι → ℝ) :
    chosen u t 1 = ∑ i, u i • cis (t i) := by simp [chosen]

theorem chosen_dir_mul (u t : ι → ℝ) (A : ℂ) :
    chosen u t A = (∑ i, u i • cis (t i))*A := by
  simp [chosen,Finset.sum_mul,mul_assoc]

theorem chosen_total_atom_balance {z : ℝ} (u t : ι → ℝ) :
    chosen u t (atomA z) + chosen u t (atomB z) = ∑ i, u i • cis (t i) := by
  simp_rw [chosen_dir_mul,← mul_add,atomA_add_atomB,mul_one]

theorem chosen_atomA {z : ℝ} (hz : z ∈ parameterBand) (u t : ι → ℝ) :
    chosen u t (atomA z) = ∑ i, (legA z*u i) • cis (t i+Real.arcsin (legB z)) := by
  rw [atomA_polar hz]
  simp [chosen,mul_smul_comm,smul_smul,cis_add,mul_comm,mul_left_comm,mul_assoc]

theorem chosen_atomB {z : ℝ} (hz : z ∈ parameterBand) (u t : ι → ℝ) :
    chosen u t (atomB z) = ∑ i, (legB z*u i) • cis (t i+Real.arcsin (legB z)-Real.pi/2) := by
  rw [atomB_polar hz]
  simp only [chosen,mul_smul_comm,smul_smul,show ∀ a b c : ℝ, a+(b-c) = a+b-c from
    fun a b c => by ring, ← cis_add, mul_comm]

private theorem chosen_late {z : ℝ} (hz : z ∈ parameterBand) (u t : ι → ℝ) :
    ((legA z*∑ i, u i : ℝ) : ℂ) - chosen u t (atomA z) =
      ∑ i, (legA z*u i) • (1-cis (t i+Real.arcsin (legB z))) := by
  rw [chosen_atomA hz,Finset.mul_sum,Complex.ofReal_sum]
  simp only [smul_sub,Finset.sum_sub_distrib,Complex.real_smul,mul_one]

theorem clean_initial_identity {z p q : ℝ} (hz : z ∈ parameterBand)
    (hc : contactEquation z p q = 0) (w t l x y late : ι → ℝ)
    (htot : (∑ i, w i • cis (t i)) = tangent p-tangent q) :
    (forestMass z p q-splitMass q+legA z*∑ i, late i) • atomA z -
      (splitMass q-legA z*∑ i, late i) • atomB z -
      chosen l t 1 - chosen x t (atomB z) + chosen y t (atomA z) =
    tangent p - chosen l t 1 +
      (∑ i, (legA z*late i) • (1-cis (t i+Real.arcsin (legB z)))) +
      (chosen (fun i => w i-x i) t (atomB z) -
        chosen (fun i => w i-y i-late i) t (atomA z)) := by
  rw [← chosen_late hz,chosen_sub,chosen_sub,chosen_sub]
  have h := a_initial_atomic_identity hz hc
  have hdir : (atomB z-atomA z)*(tangent p-tangent q) =
      chosen w t (atomB z)-chosen w t (atomA z) := by
    rw [← htot,← chosen_dir_sub,chosen_dir_mul,mul_comm]
  rw [hdir] at h
  simp only [add_smul,sub_smul]
  have hsum := atomA_add_atomB z
  let f := forestMass z p q
  let c := splitMass q
  let τ := legA z*∑ i, late i
  change f • atomA z - (c : ℂ) = _ at h
  have e1 : c • atomA z + c • atomB z = (c : ℂ) := by
    rw [← smul_add,hsum,Complex.real_smul,mul_one]
  have e2 : τ • atomA z + τ • atomB z = (τ : ℂ) := by
    rw [← smul_add,hsum,Complex.real_smul,mul_one]
  change f • atomA z - c • atomA z + τ • atomA z -
      (c • atomB z - τ • atomB z) - chosen l t 1 -
      chosen x t (atomB z) + chosen y t (atomA z) = _
  linear_combination h - e1 + e2

theorem clean_terminal_identity {z p q : ℝ} (hz : z ∈ parameterBand)
    (hc : contactEquation z p q = 0) (w t h x y : ι → ℝ) (τ : ℝ)
    (htot : (∑ i, w i • cis (t i)) = tangent p-tangent q) :
    (-(forestMass z p q-splitMass q+τ) • atomB z +
      (splitMass q-τ) • atomA z + ((forestMass z p q-2*splitMass q+τ : ℝ) : ℂ)) -
      chosen (fun i => w i-h i) t 1 -
      chosen (fun i => w i-x i) t (atomB z) +
      chosen (fun i => w i-y i) t (atomA z) =
    tangent q + chosen h t 1 + chosen x t (atomB z)-chosen y t (atomA z) := by
  rw [chosen_sub,chosen_sub,chosen_sub,chosen_dir_one w,chosen_dir_mul w t (atomA z),
    chosen_dir_mul w t (atomB z),htot]
  have hc' := a_terminal_atomic_identity (τ := τ) hz hc
  have h := atomA_add_atomB z
  rw [show atomA z = 1-atomB z by rw [← h]; abel]
  rw [show atomA z = 1-atomB z by rw [← h]; abel] at hc'
  linear_combination hc'

theorem clean_middle_identity {z p q : ℝ} (hz : z ∈ parameterBand)
    (hc : contactEquation z p q = 0) (w t y late : ι → ℝ)
    (htot : (∑ i, w i • cis (t i)) = tangent p-tangent q) :
    (forestMass z p q-splitMass q+legA z*∑ i, late i) • atomA z -
      (splitMass q-legA z*∑ i, late i) • atomB z - (splitMass q : ℂ) -
      chosen w t 1 - chosen w t (atomB z) + chosen y t (atomA z) =
    tangent (-q) + ((legA z*∑ i, late i : ℝ) : ℂ) -
      chosen (fun i => w i-y i) t (atomA z) := by
  have hh := clean_initial_identity hz hc w t w w y late htot
  have hs : tangent q - (splitMass q : ℂ) = tangent (-q) := by
    apply Complex.ext
    · simp only [splitMass,tangent_re,Complex.sub_re,Complex.ofReal_re,Real.sin_neg]
      ring
    · simp only [splitMass,tangent_im,Complex.sub_im,Complex.ofReal_im,Real.cos_neg,sub_zero]
  rw [← chosen_late hz,chosen_sub,chosen_sub,chosen_dir_one w,htot] at hh
  rw [chosen_sub,← hs,chosen_dir_one w,htot]
  rw [chosen_sub] at hh
  linear_combination hh

end Bellman.SO2.S28
