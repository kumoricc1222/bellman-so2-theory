import Bellman.Specialization.ClosedAngle
import Bellman.Triangle.Certified
open Bellman.General Bellman.SO2 Set
open scoped ComplexConjugate
noncomputable section
namespace Bellman.Specialization

theorem right_inside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    interior (right ha hb).K = triangleInterior a b := by
  ext p
  obtain ⟨hu,hv,hw,_⟩ := normals ha hb
  rw [Forest.inside,hu,hv,hw]
  change (dot (b • (-1:ℂ)) p < dot (b • (-1:ℂ)) 0 ∧
    dot (a • (-Complex.I)) p < dot (a • (-Complex.I)) 0) ∧
    dot (normal a b) p < dot (normal a b) ⟨a,0⟩ ↔
    0 < p.re ∧ 0 < p.im ∧ dot (normal a b) p < a*b
  simp only [smul_dot,mul_lt_mul_left hb,mul_lt_mul_left ha]
  simp [dot,normal,mul_comm,and_assoc]

/-- The old convention rotates the route by the inverse forest rotation. -/
theorem passive_coordinates {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : ℂ} (hq : ‖q‖ = 1) (p t : ℂ) :
    p ∈ placedInterior a b q t ↔ conj q * (p-t) ∈ interior (right ha hb).K := by
  rw [right_inside ha hb]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [add_sub_cancel_right,← mul_assoc,mul_comm (conj q),unit_mul_conj hq,one_mul]
  · exact fun h => ⟨_,h,by dsimp only; rw [← mul_assoc,unit_mul_conj hq,one_mul,sub_add_cancel]⟩

def oldScore (z : ℝ) (S : Set ℂ) :=
  sInf (supportCost (legA z) (legB z) S '' Metric.sphere (0:ℂ) 1)

theorem score_transfer {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2)
    {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    (triangle z hz hu).m S = oldScore z S := by
  have a := legA_pos (by linarith : z < 1)
  have b := legB_pos hz
  have hab := legs_sq hz.le (by linarith : z ≤ 1)
  unfold Forest.m oldScore triangle
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hh : ‖q‖ = 1 := by simpa using hq
    exact ⟨q * normal (legA z) (legB z),by simp [norm_mul,hh,normal_norm hab],
      (old_cost a b hab h e q).symm⟩
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨q,hq,rfl⟩ := (rotate hab).2.2 n (by simpa using hn)
    exact ⟨q,by simpa using hq,old_cost a b hab h e q⟩

theorem value_infimum {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2) :
    value z = sInf {l : ℝ | ∃ γ : Curve, Rectifiable γ ∧ EscapesAt z γ ∧
      (length γ).toReal = l} := by
  rw [value,dif_pos ⟨hz,hu⟩]
  unfold Forest.E Forest.lengths
  simp_rw [compatible z hz hu]

theorem old_optimality {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2)
    {M : ℝ} (hm : 0 ≤ M) (cal : (triangle z hz hu).CalibrationAt M)
    (η : Curve) (hr : Rectifiable η) (hp : 0 < oldScore z (range η)) :
    (legA z * legB z * M ≤ value z ∧
      value z ≤ legA z * legB z * (length η).toReal / oldScore z (range η)) ∧
    (M = (length η).toReal / oldScore z (range η) →
      let γ := scale (legA z * legB z / oldScore z (range η)) η
      value z = legA z * legB z * M ∧ Rectifiable γ ∧ EscapesAt z γ ∧
      (length γ).toReal = value z ∧
      ∀ ξ : Curve, Rectifiable ξ → EscapesAt z ξ → length γ ≤ length ξ) := by
  have hs := score_transfer hz hu (isCompact_range η.continuous) (range_nonempty _)
  have hR : (triangle z hz hu).R = legA z * legB z :=
    (normals (legA_pos (by linarith : z < 1)) (legB_pos hz)).2.2.2
  have g := (triangle z hz hu).global_optimality hm cal η hr (hs.symm ▸ hp)
  rw [value,dif_pos ⟨hz,hu⟩]
  simp only [hs,hR,compatible z hz hu] at g
  exact g

end Bellman.Specialization
