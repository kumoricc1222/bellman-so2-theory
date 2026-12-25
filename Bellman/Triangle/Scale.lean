import Bellman.Triangle.Escape
import Bellman.SO2.PathLength
open Set Bellman.SO2
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace Bellman.General

def scale (c : ℝ) (γ : Curve) : Curve :=
  ⟨fun t => c • γ t,by fun_prop⟩

theorem scale_length_le (γ : Curve) {c : ℝ} (hc : 0 ≤ c) :
    length (scale c γ) ≤ ENNReal.ofReal c * length γ := by
  have b : LipschitzWith ⟨c,hc⟩ (fun x : ℂ => c • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,le_refl]
    exact le_rfl
  have a := b.lipschitzOnWith.comp_eVariationOn_le
    (show MapsTo γ univ (univ : Set ℂ) from fun _ _ => trivial)
  have eq : Real.toNNReal c = (⟨c,hc⟩ : ℝ≥0) := by ext; simp [hc]
  rw [ENNReal.ofReal,eq]
  exact a

theorem scale_length (γ : Curve) {c : ℝ} (hc : 0 < c) :
    length (scale c γ) = ENNReal.ofReal c * length γ := by
  apply le_antisymm (scale_length_le γ hc.le)
  have a := scale_length_le (scale c γ) (inv_pos.mpr hc).le
  have eq : scale c⁻¹ (scale c γ) = γ := by
    apply ContinuousMap.ext
    intro t
    exact inv_smul_smul₀ hc.ne' (γ t)
  rw [eq] at a
  refine (mul_le_mul_left' a (ENNReal.ofReal c)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul]

theorem scale_rect {γ : Curve} (h : Rectifiable γ) {c : ℝ} (hc : 0 < c) :
    Rectifiable (scale c γ) := by
  unfold Rectifiable
  rw [scale_length γ hc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

namespace Forest
variable (T : Forest)

theorem similarity {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    {q : ℂ} (hq : ‖q‖ = 1) (t : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    T.m ((fun p => c • (q*p)+t) '' S) = c*T.m S := by
  let f := fun p : ℂ => c • (q*p)+t
  have eq (r : ℂ) : T.phi (f '' S) r = c*T.phi S (conj q*r) := by
    simp only [phi,f,transform h e _ _ _ hc,← mul_assoc]
    have z : dot (r*T.u) t + dot (r*T.v) t + dot (r*T.w) t = 0 := by
      rw [← add_dot,← add_dot,← mul_add,← mul_add,balance,mul_zero,dot_comm,dot_zero]
    linarith
  obtain ⟨r,hr,er,br⟩ := T.minimum h e
  obtain ⟨s,hs,es,bs⟩ := T.minimum (h.image (show Continuous f by unfold f; fun_prop)) (e.image f)
  apply le_antisymm
  · have a := bs (q*r) (by simp [norm_mul,hq,hr])
    rw [eq,← mul_assoc,mul_comm (conj q),unit_mul_conj hq,one_mul,er] at a
    exact a
  · rw [eq] at es
    exact (mul_le_mul_of_nonneg_left (br _ (by simp [norm_mul,hq,hs] : ‖conj q*s‖ = 1)) hc).trans_eq es

theorem scale_score (γ : Curve) {c : ℝ} (hc : 0 ≤ c) :
    T.m (range (scale c γ)) = c*T.m (range γ) := by
  have a := T.similarity (isCompact_range γ.continuous) (range_nonempty _)
    (q := 1) (by simp) 0 hc
  simpa only [one_mul,add_zero,← range_comp,Function.comp_def] using a

def lengths := {l : ℝ | ∃ γ : Curve, Rectifiable γ ∧ T.escapes (range γ) ∧
  (length γ).toReal = l}
def E := sInf T.lengths
theorem bounded : BddBelow T.lengths := by
  refine ⟨0,?_⟩
  rintro _ ⟨γ,_,_,rfl⟩
  exact ENNReal.toReal_nonneg

theorem candidate (γ : Curve) (h : Rectifiable γ) (a : 0 < T.m (range γ)) :
    Rectifiable (scale (T.R/T.m (range γ)) γ) ∧
    T.escapes (range (scale (T.R/T.m (range γ)) γ)) ∧
    (length (scale (T.R/T.m (range γ)) γ)).toReal = T.R*(length γ).toReal/T.m (range γ) := by
  have hc := div_pos T.pos a
  refine ⟨scale_rect h hc,?_,?_⟩
  · apply (T.criterion (isCompact_range (scale _ γ).continuous) (range_nonempty _)).mpr
    rw [scale_score _ _ hc.le,div_mul_cancel₀ _ a.ne']
  · rw [scale_length γ hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
    ring

theorem upper (γ : Curve) (h : Rectifiable γ) (a : 0 < T.m (range γ)) :
    T.E ≤ T.R*(length γ).toReal/T.m (range γ) :=
  csInf_le T.bounded ⟨_,T.candidate γ h a⟩

theorem positive_segment :
    0 < T.m (range (segmentPath 0 1).toContinuousMap) := by
  let γ := (segmentPath 0 1).toContinuousMap
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  obtain ⟨q,hq,eq,_⟩ := T.minimum h e
  have z : (0 : ℂ) ∈ range γ := ⟨0,(segmentPath 0 1).source⟩
  have o : (1 : ℂ) ∈ range γ := ⟨1,(segmentPath 0 1).target⟩
  have b (n : ℂ) : 0 ≤ support (range γ) (q*n) := by
    simpa using dot_le_support h z (q*n)
  have d (n : ℂ) : (q*n).re ≤ support (range γ) (q*n) := by
    simpa [dot] using dot_le_support h o (q*n)
  change 0 < T.m (range γ)
  by_contra! bad
  unfold phi at eq
  have bal : (q*T.u).re + (q*T.v).re + (q*T.w).re = 0 := by
    rw [← Complex.add_re,← Complex.add_re,← mul_add,← mul_add,balance,mul_zero,Complex.zero_re]
  have a : (q*T.u).re = 0 := by linarith [b T.u,b T.v,b T.w,d T.u,d T.v,d T.w]
  have c : (q*T.v).re = 0 := by linarith [b T.u,b T.v,b T.w,d T.u,d T.v,d T.w]
  have ident : det (q*T.u) (q*T.v) = ‖q‖^2 * det T.u T.v := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [det,Complex.mul_re,Complex.mul_im]; ring
  rw [hq,one_pow,one_mul,T.independent] at ident
  have hp := T.pos
  rw [← ident,det,a,c] at hp
  linarith

theorem feasible : T.lengths.Nonempty := by
  have h : Rectifiable (segmentPath 0 1).toContinuousMap := by
    unfold Rectifiable
    rw [length_segmentPath]
    exact ENNReal.ofReal_ne_top
  exact ⟨_,_,T.candidate _ h T.positive_segment⟩
end Forest
end Bellman.General
