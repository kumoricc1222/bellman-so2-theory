import Bellman.RightPilot.Arc25.SupportChain
import Bellman.RightPilot.Arc25.Cumulative

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- Position within a moving window, measured after the first i marks.
The two subwindows meet at c. -/
def cutAngle (p q x : ℝ) (g i : ℕ) :=
  if g < i then q else if g = i then x else p

def traceAt (W : Fin 3 → ℝ → ℂ) (s r l h : ℝ) (post mid pre : ℂ) (i : ℕ) :=
  if i = 0 ∨ i = 22 then 0
  else if i ≤ 8 then
    if i = 1 then W 0 l else if i = 2 then W 0 h
    else if i < 6 then W 1 s else if i = 6 then W 1 l
    else if i = 7 then W 1 h else W 1 r
  else if i = 9 then post
  else if i ≤ 13 then mid
  else if i = 14 then W 2 s else if i = 15 then W 2 l
  else if i = 16 then W 2 h else pre

set_option maxHeartbeats 4000000 in
/-- Algebraic cancellation in the circle of 22 marks. The remaining
parameters l and h need not coincide even for equal gap indices. -/
theorem trace_eval (W : Fin 3 → ℝ → ℂ) (s c r l h : ℝ) (post mid pre : ℂ)
    (A : Fin 6 → ℂ) (h0 : A 0 = W 0 s) (h1 : A 1 = post - W 1 r)
    (h2 : A 2 = mid - post) (h3 : A 3 = W 2 s - mid)
    (h4 : A 4 = pre - W 2 r) (h5 : A 5 = -pre) (hx : W 0 r = W 1 s)
    (i : Fin 23) :
    (∑ a : Fin 6, if (![1,9,10,14,17,22] a : ℕ) ≤ i.val then A a else 0) +
    (∑ d : Fin 2, ∑ j : Fin 3,
      (W j (cutAngle (![s,c] d) (![c,r] d) (![l,h] d)
        ((![1,6,15] j : ℕ) + d.val) i.val) - W j (![s,c] d))) =
    traceAt W s r l h post mid pre i.val := by
  have ha : A = ![W 0 s,post-W 1 r,mid-post,W 2 s-mid,pre-W 2 r,-pre] := by
    funext a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  rw [ha]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  fin_cases i <;>
    norm_num [cutAngle,traceAt,hx] <;> abel

def profile (z : ℝ) := windowProfile z (P z) (r z) (s z)

theorem trace_atoms {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    atoms z 0 = profile z 0 (s z) ∧
    atoms z 1 = afterQ z - profile z 1 (r z) ∧
    atoms z 2 = direction (B z-P z) - afterQ z ∧
    atoms z 3 = profile z 2 (s z) - direction (B z-P z) ∧
    atoms z 4 = beforeF z - profile z 2 (r z) ∧ atoms z 5 = -beforeF z ∧
    profile z 0 (r z) = profile z 1 (s z) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := selected_atoms lo hi
  simp only [zero_add] at h0
  refine ⟨h0,?_,?_,?_,?_,?_,xProfile_end _ _ _⟩
  · rw [← h1]
    change -(lam z : ℂ) * _ = _ - u (r z)
    ring
  · rw [← h2]
    change -(nv z : ℂ) * _ = _
    unfold nv
    ring
  · change -(lam z : ℂ) * _ = qProfile (P z) (t z) (r z) (s z) - _
    rw [← h3]
    ring
  · change (⟨0,legB z*nv z⟩ : ℂ) = _ - qProfile (P z) (t z) (r z) (r z)
    rw [qProfile_end,← h4]
    have hb := (legB_pos (by linarith only [lo] : 0 < z)).ne'
    apply Complex.ext <;> simp [nv,nu,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring
  · exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h5)

theorem trace_enclosed {z l h : ℝ} (hs : s z ≤ r z) (hl : l ∈ Icc (s z) (r z))
    (hh : h ∈ Icc (s z) (r z)) (i : Fin 23) :
    Encloses z i (traceAt (profile z) (s z) (r z) l h (afterQ z)
      (direction (B z-P z)) (beforeF z) i.val) := by
  have hs' : s z ∈ Icc (s z) (r z) := ⟨le_rfl,hs⟩
  have hr' : r z ∈ Icc (s z) (r z) := ⟨hs,le_rfl⟩
  unfold Encloses traceAt
  split_ifs
  · rfl
  · exact ⟨l,hl,Or.inl rfl⟩
  · exact ⟨h,hh,Or.inl rfl⟩
  · exact ⟨s z,hs',Or.inr rfl⟩
  · exact ⟨l,hl,Or.inr rfl⟩
  · exact ⟨h,hh,Or.inr rfl⟩
  · exact ⟨r z,hr',Or.inr rfl⟩
  · rfl
  · rfl
  · exact Or.inr ⟨s z,hs',rfl⟩
  · exact Or.inr ⟨l,hl,rfl⟩
  · exact Or.inr ⟨h,hh,rfl⟩
  · exact Or.inl rfl

end
end Bellman.RightPilot.Arc25.Gap
