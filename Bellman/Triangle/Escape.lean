import Bellman.Triangle.Basic
import Bellman.SO2.Approximation

open Set Bellman.SO2
open scoped ComplexConjugate NNReal
noncomputable section
namespace Bellman.General

theorem support_diff {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    {r : ℝ} (b : ∀ p ∈ S, ‖p‖ ≤ r) (x y : ℂ) :
    support S x - support S y ≤ ‖x-y‖ * r := by
  obtain ⟨p,hp,ep⟩ := support_attained h e x
  have a := (dot_le (x-y) p).trans (mul_le_mul_of_nonneg_left (b p hp) (norm_nonneg _))
  rw [sub_dot,ep] at a
  linarith [dot_le_support h hp y]

theorem support_cont {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    Continuous (support S) := by
  obtain ⟨p,_,b⟩ := h.exists_isMaxOn e continuous_norm.continuousOn
  suffices LipschitzWith ⟨‖p‖,norm_nonneg _⟩ (support S) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,mul_comm]
  have d := support_diff h e (r := ‖p‖) (fun _ ha => b ha)
  exact abs_sub_le_iff.mpr ⟨d x y,by rw [norm_sub_rev]; exact d y x⟩

theorem transform {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    (n q t : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    support ((fun p => c • (q*p)+t) '' S) n =
      c * support S (conj q * n) + dot n t := by
  apply le_antisymm
  · apply support_le (e.image _)
    rintro _ ⟨p,hp,rfl⟩
    rw [dot_add,dot_smul,dot_mul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (dot_le_support h hp _) hc) le_rfl
  · obtain ⟨p,hp,ep⟩ := support_attained h e (conj q*n)
    have a := dot_le_support (h.image (show Continuous (fun p : ℂ => c • (q*p)+t) by fun_prop))
      (mem_image_of_mem _ hp) n
    rwa [dot_add,dot_smul,dot_mul_right,ep] at a

namespace Forest
variable (T : Forest)
def phi (S : Set ℂ) (q : ℂ) :=
  support S (q*T.u) + support S (q*T.v) + support S (q*T.w)
def m (S : Set ℂ) := sInf (T.phi S '' Metric.sphere 0 1)
def escapes (S : Set ℂ) := ∀ q : ℂ, ‖q‖ = 1 → ∀ t : ℂ,
  ¬ S ⊆ (fun p => q*p+t) '' interior T.K

theorem minimum {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ T.phi S q = T.m S ∧ ∀ r : ℂ, ‖r‖ = 1 → T.m S ≤ T.phi S r := by
  have c := support_cont h e
  have cont : Continuous (T.phi S) :=
    ((c.comp (continuous_id.mul continuous_const)).add
      (c.comp (continuous_id.mul continuous_const))).add (c.comp (continuous_id.mul continuous_const))
  have ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨_,hg⟩ := ((isCompact_sphere (0 : ℂ) 1).image cont).exists_isLeast (ne.image _)
  obtain ⟨q,hq,rfl⟩ := hg.1
  exact ⟨q,by simpa using hq,hg.csInf_eq.symm,fun r hr => by
    unfold m; rw [hg.csInf_eq]; exact hg.2 (mem_image_of_mem _ (by simpa using hr))⟩

theorem le_m {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (r : ℝ) :
    r ≤ T.m S ↔ ∀ q : ℂ, ‖q‖ = 1 → r ≤ T.phi S q := by
  obtain ⟨q,hq,eq,b⟩ := T.minimum h e
  exact ⟨fun hr x hx => hr.trans (b x hx),fun a => eq ▸ a q hq⟩

theorem nonneg {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) : 0 ≤ T.m S := by
  apply (T.le_m h e _).mpr
  intro q _
  obtain ⟨p,hp⟩ := e
  have a := add_le_add (add_le_add (dot_le_support h hp (q*T.u))
    (dot_le_support h hp (q*T.v))) (dot_le_support h hp (q*T.w))
  rwa [← add_dot,← add_dot,← mul_add,← mul_add,balance,mul_zero,dot_comm,dot_zero] at a

theorem hull {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    T.m (convexHull ℝ S) = T.m S := by
  simp only [m,phi,support_convexHull_eq h e]

theorem moving (S : Set ℂ) : T.escapes S ↔
    ∀ q : ℂ, ‖q‖ = 1 → ∀ t : ℂ, ¬ ∀ p ∈ S, conj q*p+t ∈ interior T.K := by
  constructor
  · intro a q hq t b
    apply a q hq (-(q*t))
    intro p hp
    exact ⟨_,b p hp,by simp [mul_add,← mul_assoc,unit_mul_conj hq]⟩
  · intro a q hq t b
    apply a q hq (-(conj q*t))
    intro p hp
    obtain ⟨x,hx,rfl⟩ := b hp
    have eq : conj q*q=1 := by rw [mul_comm,unit_mul_conj hq]
    simpa [mul_add,← mul_assoc,eq] using hx

theorem fit {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (q : ℂ) :
    (∃ t, ∀ p ∈ S, conj q*p+t ∈ interior T.K) ↔ T.phi S q < T.R := by
  have face (n t a : ℂ) :
      (∀ p ∈ S, dot n (conj q*p+t) < dot n a) ↔ dot n t < dot n a - support S (q*n) := by
    simp only [dot_add,dot_mul_right,starRingEnd_self_apply]
    constructor
    · intro l
      obtain ⟨p,hp,ep⟩ := support_attained h e (q*n)
      linarith [l p hp]
    · intro l p hp
      linarith [dot_le_support h hp (q*n)]
  have equiv (t : ℂ) :
      (∀ p ∈ S, conj q*p+t ∈ interior T.K) ↔
      dot T.u t < dot T.u T.A - support S (q*T.u) ∧
      dot T.v t < dot T.v T.A - support S (q*T.v) ∧
      dot T.w t < dot T.w T.B - support S (q*T.w) := by
    rw [← face,← face,← face]
    simp only [inside,forall_and,and_assoc]
  simp_rw [equiv]
  rw [eliminate _ _ _ (by rw [T.independent]; exact T.pos.ne') T.balance]
  unfold phi
  constructor <;> intro a <;> linarith [T.area]

theorem criterion {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    T.escapes S ↔ T.R ≤ T.m S := by
  rw [moving,T.le_m h e]
  simp only [← not_lt,← T.fit h e,not_exists]

theorem escape_curve (γ : Curve) : T.escapes (range γ) ↔ T.R ≤ T.m (convexHull ℝ (range γ)) := by
  rw [T.hull (isCompact_range γ.continuous) (range_nonempty _)]
  exact T.criterion (isCompact_range γ.continuous) (range_nonempty _)

end Forest
end Bellman.General
