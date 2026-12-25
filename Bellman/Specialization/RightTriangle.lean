import Bellman.Triangle.Escape
open Set Bellman.SO2 Bellman.General
open scoped ComplexConjugate
noncomputable section
namespace Bellman.Specialization
variable {a b : ℝ}

def right (ha : 0 < a) (hb : 0 < b) : Forest where
  A := 0
  B := ⟨a,0⟩
  C := ⟨0,b⟩
  ccw := by simpa [det] using mul_pos ha hb

theorem normals (ha : 0 < a) (hb : 0 < b) :
    (right ha hb).u = b • (-1 : ℂ) ∧ (right ha hb).v = a • (-Complex.I) ∧
    (right ha hb).w = normal a b ∧ (right ha hb).R = a*b := by
  simp only [Forest.w,Forest.u,Forest.v,Forest.R,right,sub_zero,det,J]
  refine ⟨?_,?_,?_,by ring⟩ <;> apply Complex.ext <;> simp [normal]

theorem support_smul {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (n : ℂ)
    {c : ℝ} (hc : 0 ≤ c) : support S (c • n) = c * support S n := by
  apply le_antisymm
  · apply support_le e
    intro p hp
    rw [smul_dot]
    exact mul_le_mul_of_nonneg_left (dot_le_support h hp n) hc
  · obtain ⟨p,hp,eq⟩ := support_attained h e n
    simpa only [smul_dot,eq] using dot_le_support h hp (c • n)

theorem old_cost (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1)
    {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (q : ℂ) :
    (right ha hb).phi S q = supportCost a b S (q * normal a b) := by
  obtain ⟨hu,hv,hw,_⟩ := normals ha hb
  rw [Forest.phi,hu,hv,hw,mul_smul_comm,mul_smul_comm,support_smul h e _ hb.le,
    support_smul h e _ ha.le,supportCost,mul_left_comm (firstNormal a b),
    firstNormal_mul_normal hab,mul_left_comm (secondNormal a b),secondNormal_mul_normal hab]

theorem rotate (hab : a^2+b^2=1) :
    ‖firstNormal a b‖ = 1 ∧ ‖secondNormal a b‖ = 1 ∧
    ∀ n : ℂ, ‖n‖ = 1 → ∃ q : ℂ, ‖q‖ = 1 ∧ q*normal a b=n := by
  have f := congrArg norm (firstNormal_mul_normal hab)
  have g := congrArg norm (secondNormal_mul_normal hab)
  simp only [norm_mul,normal_norm hab,mul_one,norm_neg,norm_one,Complex.norm_I] at f g
  refine ⟨f,g,fun n hn => ⟨n * conj (normal a b),by simp [norm_mul,hn,normal_norm hab],?_⟩⟩
  rw [mul_assoc,mul_comm (conj _),unit_mul_conj (normal_norm hab),mul_one]

def triangle (z : ℝ) (hz : 0 < z) (hu : z ≤ 1/2) :=
  right (legA_pos (by linarith : z < 1)) (legB_pos hz)

theorem compatible (z : ℝ) (hz : 0 < z) (hu : z ≤ 1/2) (γ : Curve) :
    (triangle z hz hu).escapes (range γ) ↔ EscapesAt z γ := by
  have a := legA_pos (by linarith : z < 1)
  have b := legB_pos hz
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  have hab := legs_sq hz.le (by linarith : z ≤ 1)
  unfold triangle
  rw [Forest.criterion _ h e,Forest.le_m _ h e,(normals a b).2.2.2,
    escapesAt_iff_supportCost hz (by linarith)]
  simp_rw [old_cost a b hab h e]
  constructor
  · intro H n hn
    obtain ⟨q,hq,rfl⟩ := (rotate hab).2.2 n hn
    exact H q hq
  · intro H q hq
    exact H _ (by rw [norm_mul,hq,normal_norm hab,one_mul])
end Bellman.Specialization
