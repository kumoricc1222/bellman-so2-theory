import Bellman.Triangle.Scale
import Bellman.SO2.Rotations
import Mathlib.Analysis.Normed.Module.Convex

open Set Bellman.SO2
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

def diameter := max (dist T.A T.B) (max (dist T.A T.C) (dist T.B T.C))
theorem diameter_pos : 0 < T.diameter := by
  have h : T.A ≠ T.B := by
    intro he
    have bad := T.ccw
    rw [he,sub_self] at bad
    simp [det] at bad
  exact lt_of_lt_of_le (dist_pos.mpr h) (le_max_left _ _)

theorem vertices : T.A ∈ T.K ∧ T.B ∈ T.K ∧ T.C ∈ T.K :=
  ⟨subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp),
   subset_convexHull ℝ _ (by simp)⟩

theorem longest : ∃ x ∈ T.K, ∃ y ∈ T.K, dist y x = T.diameter := by
  obtain ⟨a,b,c⟩ := T.vertices
  unfold diameter
  rcases max_choice (dist T.A T.B) (max (dist T.A T.C) (dist T.B T.C)) with h|h
  · exact ⟨_,b,_,a,h.symm⟩
  rw [h]
  rcases max_choice (dist T.A T.C) (dist T.B T.C) with e|e
  · exact ⟨_,c,_,a,e.symm⟩
  · exact ⟨_,c,_,b,e.symm⟩

theorem dist_le {p q : ℂ} (hp : p ∈ T.K) (hq : q ∈ T.K) : dist p q ≤ T.diameter := by
  let S := ({T.A,T.B,T.C} : Set ℂ)
  have h (x : ℂ) (hx : x ∈ S) : T.K ⊆ Metric.closedBall x T.diameter := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro y hy
    have ab : dist T.A T.B ≤ T.diameter := le_max_left _ _
    have ac : dist T.A T.C ≤ T.diameter := (le_max_left _ _).trans (le_max_right _ _)
    have bc : dist T.B T.C ≤ T.diameter := (le_max_right _ _).trans (le_max_right _ _)
    have z := T.diameter_pos.le
    simp only [S,mem_insert_iff,mem_singleton_iff] at hx hy
    rw [Metric.mem_closedBall]
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | assumption | rw [dist_self]; exact z | rw [dist_comm]; assumption
  have b : T.K ⊆ Metric.closedBall q T.diameter := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro x hx
    rw [Metric.mem_closedBall,dist_comm]
    exact h x hx hq
  exact b hp

theorem strict_dist {p q : ℂ} (hp : p ∈ interior T.K) (hq : q ∈ T.K) :
    dist p q < T.diameter := by
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  by_contra! bad
  have hd := T.diameter_pos.trans_le bad
  let c := ε / (2*dist p q)
  have hc : 0 < c := div_pos he (by positivity)
  have hc' : c*dist p q = ε/2 := by unfold c; field_simp; ring
  have hi : p + c • (p-q) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hc,← dist_eq_norm,hc']
    linarith
  have a := T.dist_le (interior_subset (hb hi)) hq
  rw [dist_eq_norm,show p + c • (p-q) - q = (1+c) • (p-q) by
    rw [add_smul,one_smul]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← dist_eq_norm] at a
  linarith

theorem normal_values :
    support T.K T.u = dot T.u T.A ∧ support T.K T.v = dot T.v T.A ∧
    support T.K T.w = dot T.w T.B := by
  have e : T.K.Nonempty := ⟨_,T.vertices.1⟩
  have bound (n x : ℂ) (hx : x ∈ T.K) (h : ∀ p ∈ T.K, dot n p ≤ dot n x) :
      support T.K n = dot n x := by
    refine le_antisymm (support_le e h) (le_csSup ?_ (mem_image_of_mem _ hx))
    exact ⟨dot n x,by rintro _ ⟨p,hp,rfl⟩; exact h p hp⟩
  have a (p : ℂ) (hp : p ∈ T.K) := (T.closed ▸ hp :
    p ∈ (closedHalfPlane T.u (dot T.u T.A) ∩ closedHalfPlane T.v (dot T.v T.A)) ∩
      closedHalfPlane T.w (dot T.w T.B))
  exact ⟨bound _ _ T.vertices.1 (fun p h => (a p h).1.1),
    bound _ _ T.vertices.1 (fun p h => (a p h).1.2),
    bound _ _ T.vertices.2.1 (fun p h => (a p h).2)⟩

theorem sum_normals : support T.K T.u + support T.K T.v + support T.K T.w = T.R := by
  rw [T.normal_values.1,T.normal_values.2.1,T.normal_values.2.2,T.area]

theorem maximal_pair {x y : ℂ} (hx : x ∈ T.K) (hy : y ∈ T.K)
    (hd : dist y x = T.diameter) : T.m {x,y} = T.R := by
  have h : IsCompact ({x,y} : Set ℂ) := ((finite_singleton _).insert _).isCompact
  have e : ({x,y} : Set ℂ).Nonempty := ⟨x,by simp⟩
  apply le_antisymm
  · have b := (T.le_m h e _).mp le_rfl 1 (by simp)
    simp only [phi,one_mul] at b
    have a (p : ℂ) (hp : p ∈ ({x,y} : Set ℂ)) : p ∈ T.K := by
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with rfl|rfl <;> assumption
    refine b.trans ((add_le_add (add_le_add (support_le e ?_) (support_le e ?_))
      (support_le e ?_)).trans_eq T.area)
    · intro p hp; have m := a p hp; rw [T.closed] at m; exact m.1.1
    · intro p hp; have m := a p hp; rw [T.closed] at m; exact m.1.2
    · intro p hp; have m := a p hp; rw [T.closed] at m; exact m.2
  · apply (T.criterion h e).mp
    intro q hq t fit
    obtain ⟨a,ha,ea⟩ := fit (show x ∈ ({x,y} : Set ℂ) by simp)
    obtain ⟨b,hb,eb⟩ := fit (show y ∈ ({x,y} : Set ℂ) by simp)
    rw [← ea,← eb,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul,hq,one_mul,
      ← dist_eq_norm] at hd
    exact (T.strict_dist hb (interior_subset ha)).ne hd

theorem pair (p r : ℂ) : T.m {p,r} = T.R*dist r p/T.diameter := by
  obtain ⟨x,hx,y,hy,hd⟩ := T.longest
  let c := dist r p / T.diameter
  have hc : 0 ≤ c := div_nonneg dist_nonneg T.diameter_pos.le
  have eq : ‖c • (y-x)‖ = ‖r-p‖ := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg hc,← dist_eq_norm,hd,← dist_eq_norm]
    exact div_mul_cancel₀ _ T.diameter_pos.ne'
  have rot : ∃ q : ℂ, ‖q‖ = 1 ∧ q*(c • (y-x)) = r-p := by
    by_cases z : c • (y-x) = 0
    · rw [z,norm_zero] at eq
      exact ⟨1,norm_one,by rw [z,mul_zero,norm_eq_zero.mp eq.symm]⟩
    · exact ⟨(r-p)/(c • (y-x)),by rw [norm_div,← eq,div_self (norm_ne_zero_iff.mpr z)],
        div_mul_cancel₀ _ z⟩
  obtain ⟨q,hq,hr⟩ := rot
  have h : IsCompact ({x,y} : Set ℂ) := ((finite_singleton _).insert _).isCompact
  have f := T.similarity h ⟨x,by simp⟩ hq (p-c • (q*x)) hc
  rw [mul_smul_comm,mul_sub,smul_sub] at hr
  have a : c • (q*y) + (p-c • (q*x)) = r := by
    calc
      _ = (c • (q*y) - c • (q*x)) + p := by abel
      _ = r := by rw [hr,sub_add_cancel]
  simp only [image_insert_eq,image_singleton,add_sub_cancel,a,T.maximal_pair hx hy hd] at f
  rw [f]; unfold c; ring

theorem segment_score (p r : ℂ) : T.m (convexHull ℝ ({p,r} : Set ℂ)) =
    T.R*dist r p/T.diameter := by
  rw [T.hull (((finite_singleton _).insert _).isCompact) ⟨p,by simp⟩,T.pair]
theorem point (p : ℂ) : T.m {p} = 0 := by simpa using T.pair p p

theorem matrix_poses (S : Set ℂ) : T.escapes S ↔
    ∀ M : PlaneMatrix, M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ → ∀ t : ℂ,
      ¬ S ⊆ (fun p => matrixAct M p + t) '' interior T.K := by
  constructor
  · intro h M hM t
    obtain ⟨q,hq,rfl⟩ := exists_rotationMatrix_of_SO hM
    simpa only [matrixAct_rotationMatrix] using h q hq t
  · intro h q hq t
    simpa only [matrixAct_rotationMatrix] using h (rotationMatrix q) (rotationMatrix_mem_SO q hq) t

end Bellman.General.Forest
