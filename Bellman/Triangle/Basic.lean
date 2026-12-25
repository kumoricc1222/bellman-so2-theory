import Bellman.SO2.Triangle

open Set Bellman.SO2
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General

def det (x y : ℂ) := x.re * y.im - x.im * y.re
def J (x : ℂ) : ℂ := ⟨-x.im,x.re⟩

theorem det_J (x y : ℂ) : dot (J x) y = det x y := by unfold dot J det; ring
theorem norm_J (x : ℂ) : ‖J x‖ = ‖x‖ := by
  have h : J x = Complex.I * x := by apply Complex.ext <;> simp [J]
  rw [h, norm_mul, Complex.norm_I, one_mul]

structure Forest where
  A : ℂ
  B : ℂ
  C : ℂ
  ccw : 0 < det (B-A) (C-A)

theorem orient (a b c : ℂ) (h : det (b-a) (c-a) ≠ 0) :
    ∃ T : Forest, ({T.A,T.B,T.C} : Set ℂ) = {a,b,c} ∧
      det (T.B-T.A) (T.C-T.A) = |det (b-a) (c-a)| := by
  rcases lt_or_gt_of_ne h with hn|hp
  · have e : det (c-a) (b-a) = -det (b-a) (c-a) := by unfold det; ring
    exact ⟨⟨a,c,b,by rw [e]; exact neg_pos.mpr hn⟩,by simp [Set.pair_comm],e.trans (abs_of_neg hn).symm⟩
  · exact ⟨⟨a,b,c,hp⟩,rfl,(abs_of_pos hp).symm⟩

theorem solve (u v : ℂ) (h : det u v ≠ 0) (x y : ℝ) :
    ∃ t, dot u t = x ∧ dot v t = y := by
  refine ⟨⟨(x*v.im-y*u.im)/det u v,(y*u.re-x*v.re)/det u v⟩,?_,?_⟩ <;>
    unfold dot <;> field_simp <;> unfold det <;> ring

theorem eliminate (u v w : ℂ) (h : det u v ≠ 0) (b : u+v+w=0) (x y z : ℝ) :
    (∃ t, dot u t < x ∧ dot v t < y ∧ dot w t < z) ↔ 0 < x+y+z := by
  have bal (p : ℂ) : dot u p + dot v p + dot w p = 0 := by
    rw [← add_dot, ← add_dot, b, dot_comm, dot_zero]
  constructor
  · rintro ⟨t,ht,hv,hw⟩
    linarith [bal t]
  · intro hp
    obtain ⟨t,h₁,h₂⟩ := solve u v h (x-(x+y+z)/3) (y-(x+y+z)/3)
    exact ⟨t,by linarith,by linarith,by linarith [bal t]⟩

namespace Forest
variable (T : Forest)
def R := det (T.B-T.A) (T.C-T.A)
def u := J (T.C-T.A)
def v := -J (T.B-T.A)
def w := -(T.u+T.v)
def K := convexHull ℝ ({T.A,T.B,T.C} : Set ℂ)
theorem pos : 0 < T.R := T.ccw
theorem balance : T.u + T.v + T.w = 0 := add_neg_cancel _
theorem independent : det T.u T.v = T.R := by simp [u,v,J,R,det]; ring
theorem third : T.w = -J (T.C-T.B) := by apply Complex.ext <;> simp [w,u,v,J] <;> ring
theorem sides : ‖T.u‖ = dist T.C T.A ∧ ‖T.v‖ = dist T.B T.A ∧ ‖T.w‖ = dist T.C T.B := by
  rw [third]; simp [u,v,norm_J,dist_eq_norm]
theorem projections :
    dot T.u T.B = dot T.u T.A - T.R ∧ dot T.u T.C = dot T.u T.A ∧
    dot T.v T.B = dot T.v T.A ∧ dot T.v T.C = dot T.v T.A - T.R ∧
    dot T.w T.B = dot T.w T.A + T.R ∧ dot T.w T.C = dot T.w T.A + T.R := by
  simp only [w,u,v,neg_dot,add_dot,det_J, R,det,Complex.sub_re,Complex.sub_im]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
theorem area : dot T.u T.A + dot T.v T.A + dot T.w T.B = T.R := by
  rw [T.projections.2.2.2.2.1,w,neg_dot,add_dot]; ring

theorem closed : T.K = (closedHalfPlane T.u (dot T.u T.A) ∩
    closedHalfPlane T.v (dot T.v T.A)) ∩ closedHalfPlane T.w (dot T.w T.B) := by
  obtain ⟨hu,hc,hb,hv,hw,hc'⟩ := T.projections
  have hr := T.pos
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl <;> simp only [mem_inter_iff,closedHalfPlane,mem_setOf_eq] <;>
        exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    · exact ((closedHalfPlane_convex _ _).inter (closedHalfPlane_convex _ _)).inter
        (closedHalfPlane_convex _ _)
  · intro p hp
    obtain ⟨⟨hp₁,hp₂⟩,hp₃⟩ := hp
    change dot T.u p ≤ dot T.u T.A at hp₁
    change dot T.v p ≤ dot T.v T.A at hp₂
    change dot T.w p ≤ dot T.w T.B at hp₃
    let x := (dot T.u T.A - dot T.u p)/T.R
    let y := (dot T.v T.A - dot T.v p)/T.R
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hp₁) hr.le
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hp₂) hr.le
    have hz : 0 ≤ 1-x-y := by
      simp only [w,neg_dot,add_dot] at hp₃ hw
      dsimp [x,y]
      field_simp
      apply div_nonneg _ hr.le
      linarith
    let a : Fin 3 → ℝ := ![1-x-y,x,y]
    let P : Fin 3 → ℂ := ![T.A,T.B,T.C]
    have ha : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ a i := by
      intro i _
      fin_cases i
      exact hz
      exact hx
      exact hy
    have hs : ∑ i, a i = 1 := by simp [a,Fin.sum_univ_succ] <;> ring
    have hm : ∀ i, P i ∈ ({T.A,T.B,T.C} : Set ℂ) := by
      intro i; fin_cases i <;> simp [P]
    have mem := (convex_convexHull ℝ _).sum_mem ha hs
      (fun i _ => subset_convexHull ℝ _ (hm i))
    have eq : ∑ i, a i • P i = p := by
      simp only [a,P,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,add_zero]
      have ne := hr.ne'
      apply Complex.ext <;>
        simp only [x,y,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
          smul_eq_mul] <;> field_simp <;>
        simp only [R,u,v,neg_dot,det_J,det,Complex.sub_re,Complex.sub_im] <;> ring
    rwa [eq] at mem

theorem inside (p : ℂ) : p ∈ interior T.K ↔
    (dot T.u p < dot T.u T.A ∧ dot T.v p < dot T.v T.A) ∧ dot T.w p < dot T.w T.B := by
  have hr := T.pos
  obtain ⟨h₁,_,_,h₂,h₃,_⟩ := T.projections
  have nu : T.u ≠ 0 := by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₁; linarith
  have nv : T.v ≠ 0 := by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₂; linarith
  have nw : T.w ≠ 0 := by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₃; linarith
  rw [closed,interior_inter,interior_inter,interior_halfPlane nu,interior_halfPlane nv,
    interior_halfPlane nw]
  rfl
end Forest
end Bellman.General
