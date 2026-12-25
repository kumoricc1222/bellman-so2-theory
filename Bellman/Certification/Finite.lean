import Bellman.Certification.Events
open Set Bellman.SO2
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General

def axes (d : ℂ) : Set ℂ := {d / (‖d‖ * Complex.I),d / (-(‖d‖ * Complex.I))}

theorem transverse {q d : ℂ} (hq : ‖q‖ = 1) (hd : d ≠ 0) (b : dot q d = 0) :
    q ∈ axes d := by
  let z := conj q*d
  have hn : ‖z‖ = ‖d‖ := by simp [z,norm_mul,hq]
  have hr : z.re = 0 := (dot_eq_re q d).symm.trans b
  have hi : z.im^2 = ‖d‖^2 := by
    rw [← hn,Complex.sq_norm,Complex.normSq_apply,hr]
    ring
  have hz : z = ‖d‖ * Complex.I ∨ z = -(‖d‖ * Complex.I) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h|h
    · left; apply Complex.ext <;> simp [hr,h]
    · right; apply Complex.ext <;> simp [hr,h]
  have e : q = d/z := by
    rw [eq_div_iff (norm_ne_zero_iff.mp (by rw [hn]; exact norm_ne_zero_iff.mpr hd))]
    unfold z; rw [← mul_assoc,unit_mul_conj hq,one_mul]
  simp only [axes,mem_insert_iff,mem_singleton_iff]
  rcases hz with h|h
  · left; rwa [← h]
  · right; rwa [← h]

def events (S : Set ℂ) (w : ℂ) := ⋃ x ∈ S, ⋃ y ∈ S, axes (conj w * (x-y))

theorem finite_events {S : Set ℂ} (h : S.Finite) (w : ℂ) : (events S w).Finite :=
  h.biUnion fun _ _ => h.biUnion fun _ _ => (finite_singleton _).insert _

theorem tie_mem {q w : ℂ} (hq : ‖q‖ = 1) (hw : w ≠ 0) {S : Set ℂ}
    (ht : Tie S (q*w)) : q ∈ events S w := by
  obtain ⟨x,hx,y,hy,hne,a,b⟩ := ht
  refine mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hy,?_⟩⟩
  apply transverse hq (mul_ne_zero (by simpa using hw) (sub_ne_zero.mpr hne))
  rw [dot_comm,← dot_mul_right,mul_comm w,dot_comm,dot_sub,a,b,sub_self]

namespace Forest
variable (T : Forest)
def schedule (S : Set ℂ) := events S T.u ∪ events S T.v ∪ events S T.w

theorem finite_schedule {S : Set ℂ} (h : S.Finite) : (T.schedule S).Finite :=
  ((finite_events h _).union (finite_events h _)).union (finite_events h _)

theorem finite_check {S : Set ℂ} (h : S.Finite) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : T.escapes S ↔
    ∀ q ∈ T.schedule S, ‖q‖ = 1 → T.R ≤ T.phi S q := by
  constructor
  · intro a q _ hq
    exact (T.le_m h.isCompact ⟨x,hx⟩ _).mp
      ((T.criterion h.isCompact ⟨x,hx⟩).mp a) q hq
  intro a
  apply (T.event_criterion h hx hy hne).mpr
  intro q hq ht
  apply a q _ hq
  obtain ⟨h₁,_,_,h₂,h₃,_⟩ := T.projections
  have hr := T.pos
  rcases ht with b|b|b
  · exact Or.inl (Or.inl (tie_mem hq (by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₁; linarith) b))
  · exact Or.inl (Or.inr (tie_mem hq (by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₂; linarith) b))
  · exact Or.inr (tie_mem hq (by intro e; rw [e,dot_comm,dot_zero,dot_comm,dot_zero] at h₃; linarith) b)
end Forest
end Bellman.General
