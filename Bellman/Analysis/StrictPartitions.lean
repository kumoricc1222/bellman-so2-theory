import Bellman.Triangle.Existence
import Bellman.SO2.Rotations

open Set Bellman.SO2
open scoped ENNReal
noncomputable section
namespace Bellman.Analysis

def partitionSum (γ : Curve) (u : ℕ → unitInterval) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, edist (γ (u (i+1))) (γ (u i))

private theorem append_time (γ : Curve) {v : ℕ → unitInterval} {m : ℕ}
    (h₀ : v 0 = 0) (hv : Monotone v) (hs : ∀ i < m, v i < v (i+1))
    (x : unitInterval) (hx : v m ≤ x) :
    ∃ (w : ℕ → unitInterval) (k : ℕ), w 0 = 0 ∧ Monotone w ∧
      (∀ i < k, w i < w (i+1)) ∧ w k = x ∧
      partitionSum γ w k = partitionSum γ v m + edist (γ x) (γ (v m)) := by
  rcases hx.eq_or_lt with e|lt
  · exact ⟨v,m,h₀,hv,hs,e,by rw [e,edist_self,add_zero]⟩
  let w (i : ℕ) := if i ≤ m then v i else x
  have eq (i : ℕ) (hi : i ≤ m) : w i = v i := if_pos hi
  have endv : w (m+1) = x := if_neg (by omega)
  refine ⟨w,m+1,(eq 0 (Nat.zero_le m)).trans h₀,?_,?_,endv,?_⟩
  · intro i j hij
    by_cases h : j ≤ m
    · rw [eq j h,eq i (hij.trans h)]; exact hv hij
    · rw [show w j = x from if_neg h]
      by_cases hi : i ≤ m
      · rw [eq i hi]; exact (hv hi).trans lt.le
      · exact le_of_eq (if_neg hi)
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|h
    · subst i; rw [eq m le_rfl,endv]; exact lt
    · rw [eq i h.le,eq (i+1) h]; exact hs i h
  · unfold partitionSum
    rw [Finset.sum_range_succ,endv,eq m le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [eq i h.le,eq (i+1) h]

/-- Only the first n steps are read. They run strictly from 0 to 1.
The supremum identity also holds when the curve has infinite length. -/
theorem length_strict_partitions (γ : Curve) :
    length γ = ⨆ p : {p : ℕ × (ℕ → unitInterval) // p.2 0 = 0 ∧
        Monotone p.2 ∧ (∀ i < p.1, p.2 i < p.2 (i+1)) ∧ p.2 p.1 = 1},
      partitionSum γ p.val.2 p.val.1 := by
  apply le_antisymm
  · unfold length eVariationOn
    apply iSup_le
    rintro ⟨n,⟨u,hu,_⟩⟩
    have aux (j : ℕ) : ∃ (v : ℕ → unitInterval) (m : ℕ), v 0 = 0 ∧ Monotone v ∧
        (∀ i < m, v i < v (i+1)) ∧ v m = u j ∧ partitionSum γ u j ≤ partitionSum γ v m := by
      induction j with
      | zero =>
        obtain ⟨v,m,a,b,c,d,_⟩ := append_time γ (v := fun _ => 0) (m := 0) rfl
          monotone_const (by simp) (u 0) bot_le
        exact ⟨v,m,a,b,c,d,by simp [partitionSum]⟩
      | succ j ih =>
        obtain ⟨v,m,a,b,c,d,e⟩ := ih
        obtain ⟨w,k,f,g,h,i,l⟩ := append_time γ a b c (u (j+1)) (d ▸ hu j.le_succ)
        refine ⟨w,k,f,g,h,i,?_⟩
        rw [l,d,show partitionSum γ u (j+1) =
          partitionSum γ u j + edist (γ (u (j+1))) (γ (u j)) by
            unfold partitionSum; rw [Finset.sum_range_succ]]
        exact add_le_add e le_rfl
    obtain ⟨v,m,a,b,c,_,e⟩ := aux n
    obtain ⟨w,k,f,g,h,i,l⟩ := append_time γ a b c 1 le_top
    apply le_iSup_of_le ⟨(k,w),f,g,h,i⟩
    change partitionSum γ u n ≤ partitionSum γ w k
    rw [l]
    exact e.trans le_self_add
  · exact iSup_le fun p => eVariationOn.sum_le γ p.val.1 p.property.2.1 (fun _ => trivial)

theorem reverse_curve (γ : Curve) :
    ∃ η : Curve, (∀ t, η t = γ (unitInterval.symm t)) ∧
      length η = length γ ∧ range η = range γ := by
  let p : Path (γ 0) (γ 1) := ⟨γ,rfl,rfl⟩
  refine ⟨p.symm.toContinuousMap,fun _ => rfl,length_path_symm p,?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨unitInterval.symm t,rfl⟩
  · rintro ⟨t,rfl⟩
    refine ⟨unitInterval.symm t,?_⟩
    change γ (unitInterval.symm (unitInterval.symm t)) = γ t
    simp

end Bellman.Analysis

namespace Bellman.General.Forest

open scoped ComplexConjugate in
theorem placement_interior (K : Set ℂ) {q : ℂ} (hq : ‖q‖ = 1) (t : ℂ) :
    (fun x => q*x+t) '' interior K = interior ((fun x => q*x+t) '' K) := by
  let e : ℂ ≃ₜ ℂ := {
    toFun := fun x => q*x+t
    invFun := fun y => conj q*(y-t)
    left_inv := by
      intro x
      dsimp only
      rw [add_sub_cancel_right,← mul_assoc,mul_comm (conj q),unit_mul_conj hq,one_mul]
    right_inv := by
      intro y
      dsimp only
      rw [← mul_assoc,unit_mul_conj hq,one_mul,sub_add_cancel]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact e.image_interior K

theorem matrix_placements (T : Forest) (S : Set ℂ) :
    T.escapes S ↔ ∀ M : PlaneMatrix, M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ →
      ∀ t : ℂ, ¬ S ⊆ (fun p => matrixAct M p + t) '' interior T.K := by
  constructor
  · intro h M hM t
    obtain ⟨q,hq,rfl⟩ := exists_rotationMatrix_of_SO hM
    simpa only [matrixAct_rotationMatrix] using h q hq t
  · intro h q hq t
    simpa only [matrixAct_rotationMatrix] using h (rotationMatrix q) (rotationMatrix_mem_SO q hq) t

theorem scale_to_threshold_one (T : Forest) (γ : Curve) :
    (T.escapes (range γ) ↔ 1 ≤ T.m (range (Bellman.General.scale T.R⁻¹ γ))) ∧
    length (Bellman.General.scale T.R⁻¹ γ) = ENNReal.ofReal T.R⁻¹ * length γ := by
  refine ⟨?_,scale_length γ (inv_pos.mpr T.pos)⟩
  rw [T.criterion (isCompact_range γ.continuous) (range_nonempty _),
    T.scale_score γ (inv_pos.mpr T.pos).le,le_inv_mul_iff₀ T.pos,mul_one]

end Bellman.General.Forest
