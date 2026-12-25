import Bellman.Calibration.Angles
import Bellman.Calibration.Cuts
import Bellman.SO2.PathLength
import Mathlib.Analysis.Normed.Module.Convex
open Set Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

theorem hull_distance {X Y : Set ℂ} {d : ℝ}
    (b : ∀ x ∈ X, ∀ y ∈ Y, dist y x ≤ d) :
    ∀ x ∈ convexHull ℝ X, ∀ y ∈ convexHull ℝ Y, dist y x ≤ d := by
  intro x hx y hy
  have h : convexHull ℝ Y ⊆ Metric.closedBall x d := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro q hq
    rw [Metric.mem_closedBall,dist_comm]
    have s : convexHull ℝ X ⊆ Metric.closedBall q d := by
      apply convexHull_min _ (convex_closedBall _ _)
      intro p hp
      rw [Metric.mem_closedBall,dist_comm]
      exact b p hp q hq
    exact s hx
  exact h hy

def chordPoint (o v : ℂ) (a s : ℝ) :=
  (1-s) • arcAt o v (-a) + s • arcAt o v a

theorem projection (o v : ℂ) (a s : ℝ) :
    chordPoint o v a s = o + v * ⟨Real.cos a,(2*s-1)*Real.sin a⟩ := by
  apply Complex.ext <;> simp only [chordPoint,arcAt,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,cis_re,cis_im,
    Real.sin_neg,Real.cos_neg] <;> ring

theorem sagitta {a t : ℝ} (ha : 0 ≤ a) (hp : a ≤ Real.pi/2) (ht : |t| ≤ a) (o v : ℂ) :
    ∃ s ∈ Icc (0:ℝ) 1, dist (arcAt o v t) (chordPoint o v a s) ≤ ‖v‖*(1-Real.cos a) := by
  have h : |Real.sin t| ≤ Real.sin a := by
    rw [abs_le] at ht ⊢
    have u : -(Real.pi/2) ≤ t := by linarith [ht.1]
    have w : t ≤ Real.pi/2 := by linarith [ht.2]
    have l := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(Real.pi/2) ≤ -a) w ht.1
    rw [Real.sin_neg] at l
    exact ⟨l,Real.sin_le_sin_of_le_of_le_pi_div_two u hp ht.2⟩
  have ex : ∃ s ∈ Icc (0:ℝ) 1, (2*s-1)*Real.sin a = Real.sin t := by
    rcases (abs_nonneg _).trans h |>.eq_or_lt with z|p
    · have e := abs_le.mp h
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    · refine ⟨(Real.sin t + Real.sin a)/(2*Real.sin a),⟨div_nonneg
        (by linarith [(abs_le.mp h).1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp h).2])⟩,?_⟩
      field_simp; ring
  obtain ⟨s,hs,eq⟩ := ex
  refine ⟨s,hs,?_⟩
  have b : Real.cos a ≤ Real.cos t := by
    have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos] : a ≤ Real.pi) ht
    rwa [Real.cos_abs] at c
  have id : cis t - (⟨Real.cos a,Real.sin t⟩ : ℂ) = ((Real.cos t-Real.cos a : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,cis_re,cis_im,Complex.ofReal_re,Complex.ofReal_im,sub_self]
  rw [projection,eq,arcAt,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,id,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr b)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one t]) (norm_nonneg _)

theorem peak (o v : ℂ) (a s : ℝ) :
    ‖v‖*(1-Real.cos a) ≤ dist (arcAt o v 0) (chordPoint o v a s) := by
  rw [projection,arcAt,cis_zero,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := Complex.abs_re_le_norm ((1 : ℂ) - ⟨Real.cos a,(2*s-1)*Real.sin a⟩)
  rw [Complex.sub_re,Complex.one_re] at h
  exact (le_abs_self _).trans h

theorem two_arcs (o v p w : ℂ) {a b t u d : ℝ}
    (ha : 0 ≤ a) (hp : a ≤ Real.pi/2) (ht : |t| ≤ a)
    (hb : 0 ≤ b) (hq : b ≤ Real.pi/2) (hu : |u| ≤ b)
    (endpoints : ∀ i ∈ ({-a,a} : Set ℝ), ∀ j ∈ ({-b,b} : Set ℝ),
      dist (arcAt p w j) (arcAt o v i) ≤ d) :
    dist (arcAt p w u) (arcAt o v t) ≤ d + (‖v‖*(2*a)^2+‖w‖*(2*b)^2)/8 := by
  obtain ⟨s,hs,es⟩ := sagitta ha hp ht o v
  obtain ⟨r,hr,er⟩ := sagitta hb hq hu p w
  simp only [dist_eq_norm] at endpoints
  have mid : dist (chordPoint p w b r) (chordPoint o v a s) ≤ d := by
    rw [dist_eq_norm]
    exact segment_difference_le _ _ _ _ (endpoints (-a) (by simp) (-b) (by simp))
      (endpoints a (by simp) (-b) (by simp)) (endpoints (-a) (by simp) b (by simp))
      (endpoints a (by simp) b (by simp)) hs hr
  have ea := radius_sagitta_le (h := 2*a) (norm_nonneg v)
  have eb := radius_sagitta_le (h := 2*b) (norm_nonneg w)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ea eb
  rw [dist_comm] at es
  linarith only [ea,eb,mid,es,er,dist_triangle (arcAt p w u) (chordPoint p w b r) (arcAt o v t),
    dist_triangle (chordPoint p w b r) (chordPoint o v a s) (arcAt o v t)]
end Bellman.General
