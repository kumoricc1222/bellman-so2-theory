import Bellman.SO2.Model
import Mathlib.Topology.Path
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Length and concatenation of line segments and circular arcs

The circular arc length follows from ordered polygonal partitions. The
upper bound uses the norm of the derivative. The lower bound uses the
first-order exponential error on each small chord.
-/

open Set
open scoped ENNReal

namespace Bellman.SO2

noncomputable def cis (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

@[simp] theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

noncomputable def tangent (t : ℝ) : ℂ := cis t * Complex.I

@[simp] theorem tangent_re (t : ℝ) : (tangent t).re = -Real.sin t := by
  simp [tangent, Complex.mul_re]

@[simp] theorem tangent_im (t : ℝ) : (tangent t).im = Real.cos t := by
  simp [tangent, Complex.mul_im]

@[simp] theorem norm_tangent (t : ℝ) : ‖tangent t‖ = 1 := by simp [tangent, norm_mul]

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Motion on a circle with center O and initial radius vector v. -/
noncomputable def arcAt (O v : ℂ) (t : ℝ) : ℂ := O + v * cis t

noncomputable def arcPath (O v : ℂ) (p q : ℝ) : Path (arcAt O v p) (arcAt O v q) where
  toFun t := arcAt O v (p + (q-p)*(t : ℝ))
  continuous_toFun := by
    unfold arcAt cis
    fun_prop
  source' := by simp
  target' := by simp

noncomputable def segmentPath (A B : ℂ) : Path A B where
  toFun t := A + (t : ℝ) • (B-A)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem length_eq_variation_extend {A B : ℂ} (P : Path A B) :
    length P.toContinuousMap = eVariationOn P.extend (Icc (0 : ℝ) 1) := by
  have h := eVariationOn.comp_eq_of_monotoneOn P.extend
    ((↑) : unitInterval → ℝ)
    ((show Monotone ((↑) : unitInterval → ℝ) from fun _ _ h => h).monotoneOn univ)
  rw [image_univ, Subtype.range_coe] at h
  unfold length
  rw [← h]
  apply eVariationOn.eq_of_eqOn
  intro t _
  change P t = P.extend t
  exact (P.extend_extends' t).symm

theorem length_path_trans {A B C : ℂ} (P : Path A B) (Q : Path B C) :
    length (P.trans Q).toContinuousMap = length P.toContinuousMap + length Q.toContinuousMap := by
  simp only [length_eq_variation_extend]
  have hsplit := eVariationOn.Icc_add_Icc (P.trans Q).extend (s := univ)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) ≤ 1 by norm_num) (mem_univ _)
  simp only [univ_inter] at hsplit
  rw [← hsplit]
  congr 1
  · have hl : EqOn (P.trans Q).extend (P.extend ∘ fun t => 2*t) (Icc 0 (1/2)) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [Path.extend_extends _ ht']
      change (if t ≤ 1/2 then P.extend (2*t) else Q.extend (2*t-1)) = P.extend (2*t)
      rw [if_pos ht.2]
    have hm : Monotone (fun t : ℝ => 2*t) := fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
    rw [eVariationOn.eq_of_eqOn hl, eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn _)]
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (0 : ℝ) ≤ 2*t ∧ 2*t ≤ 1
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    · intro hx
      exact ⟨x/2, ⟨by linarith only [hx.1], by linarith only [hx.2]⟩, by ring⟩
  · have hr : EqOn (P.trans Q).extend (Q.extend ∘ fun t => 2*t-1) (Icc (1/2) 1) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans ht.1, ht.2⟩
      rw [Path.extend_extends _ ht']
      change (if t ≤ 1/2 then P.extend (2*t) else Q.extend (2*t-1)) = Q.extend (2*t-1)
      rcases eq_or_lt_of_le ht.1 with he | hlt
      · rw [← he]
        norm_num [P.extend_one, Q.extend_zero]
      · rw [if_neg (not_le.mpr hlt)]
    have hm : Monotone (fun t : ℝ => 2*t-1) := fun _ _ h =>
      sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
    rw [eVariationOn.eq_of_eqOn hr, eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn _)]
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (0 : ℝ) ≤ 2*t-1 ∧ 2*t-1 ≤ 1
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    · intro hx
      exact ⟨(x+1)/2, ⟨by linarith only [hx.1], by linarith only [hx.2]⟩, by ring⟩

private theorem variation_le_of_dist_le (f : ℝ → ℂ) {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → dist (f t) (f s) ≤ K*(t-s)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (K * (b-a)) := by
  apply iSup_le
  rintro ⟨n, t, ht, hm⟩
  simp only [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, K * (t (i+1) - t i) :=
      Finset.sum_le_sum fun i _ => h (hm i) (hm (i+1)) (ht (Nat.le_succ i))
    _ = K * (t n - t 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ K * (b-a) := mul_le_mul_of_nonneg_left (by linarith only [(hm n).2, (hm 0).1]) hK

theorem length_segmentPath (A B : ℂ) :
    length (segmentPath A B).toContinuousMap = ENNReal.ofReal ‖B-A‖ := by
  rw [length_eq_variation_extend]
  have he : EqOn (segmentPath A B).extend (fun t : ℝ => A + t • (B-A)) (Icc 0 1) := by
    intro t ht
    rw [Path.extend_extends _ ht]
    rfl
  rw [eVariationOn.eq_of_eqOn he]
  apply le_antisymm
  · simpa using variation_le_of_dist_le (fun t : ℝ => A+t • (B-A)) (a := 0) (b := 1)
      (norm_nonneg (B-A)) (by
        intro s t _ _ h
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 h), mul_comm])
  · have h := eVariationOn.edist_le (fun t : ℝ => A+t • (B-A))
      (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simpa [edist_dist, dist_eq_norm] using h

theorem dist_arcAt_le (O v : ℂ) (s t : ℝ) :
    dist (arcAt O v t) (arcAt O v s) ≤ ‖v‖ * |t-s| := by
  have hder (x : ℝ) : HasDerivAt (arcAt O v) (v * cis x * Complex.I) x := by
    simpa only [arcAt, cis, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, mul_assoc]
      using (((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp.const_mul v).const_add O
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => by simp [norm_mul])
    convex_univ (mem_univ _) (mem_univ _)

private theorem arc_chord_lower (O v : ℂ) {s t : ℝ} (h₀ : 0 ≤ t-s) (h₁ : t-s ≤ 1) :
    ‖v‖ * ((t-s) - (t-s)^2) ≤ dist (arcAt O v t) (arcAt O v s) := by
  let w : ℂ := (↑(t-s) : ℂ) * Complex.I
  have hw : ‖w‖ = t-s := by
    simp only [w, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg h₀]
  have he := Complex.norm_exp_sub_one_sub_id_le (show ‖w‖ ≤ 1 by rwa [hw])
  have he' := norm_sub_le (Complex.exp w - 1) ((Complex.exp w - 1) - w)
  rw [sub_sub_cancel, hw] at he'
  rw [hw] at he
  calc
    _ ≤ ‖v‖ * ‖Complex.exp w - 1‖ := mul_le_mul_of_nonneg_left
      (by linarith only [he, he']) (norm_nonneg _)
    _ = _ := by
      have ht : cis t = cis s * cis (t-s) := by rw [← cis_add]; congr 1; ring
      rw [dist_eq_norm, arcAt, arcAt, add_sub_add_left_eq_sub, ht]
      conv_rhs =>
        rw [show v * (cis s * cis (t - s)) - v * cis s = v * cis s * (cis (t-s)-1) by ring,
          norm_mul, norm_mul, norm_cis, mul_one]
      rfl

theorem variation_arcAt (O v : ℂ) {p q : ℝ} (hpq : p ≤ q) :
    eVariationOn (arcAt O v) (Icc p q) = ENNReal.ofReal (‖v‖*(q-p)) := by
  classical
  have hup := variation_le_of_dist_le (arcAt O v) (a := p) (b := q) (norm_nonneg v)
    (by
      intro s t _ _ h
      simpa only [abs_of_nonneg (sub_nonneg.2 h)] using dist_arcAt_le O v s t)
  refine le_antisymm hup ?_
  have hfin : eVariationOn (arcAt O v) (Icc p q) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  by_contra! hlt
  let gap := ‖v‖ * (q-p) - (eVariationOn (arcAt O v) (Icc p q)).toReal
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (max (q-p) (‖v‖*(q-p)^2/gap))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn₂ := (le_max_right _ _).trans_lt hn
  have hn₀ : (0 : ℝ) < n := (sub_nonneg.2 hpq).trans_lt hn₁
  have hn' : (0 : ℝ) ≤ n := hn₀.le
  let u (i : ℕ) := p + (q-p)*(i : ℝ)/n
  have hu : MonotoneOn u (Iic n) := by
    intro x _ y _ hxy
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (sub_nonneg.2 hpq)) hn') _
  have hmem (i : ℕ) (hi : i ≤ n) : u i ∈ Icc p q := by
    have hiv : (i : ℝ) ≤ n := by exact_mod_cast hi
    constructor
    · exact le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (sub_nonneg.2 hpq) (Nat.cast_nonneg i)) hn')
    · have h' := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hiv (sub_nonneg.2 hpq)) hn'
      rw [mul_div_cancel_right₀ _ hn₀.ne'] at h'
      dsimp only [u]
      linarith only [h']
  have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (arcAt O v) hu hmem
  have hchord (i : ℕ) :
      ‖v‖ * ((q-p)/n - ((q-p)/n)^2) ≤ dist (arcAt O v (u (i+1))) (arcAt O v (u i)) := by
    have he : u (i+1) - u i = (q-p)/n := by simp only [u, Nat.cast_add, Nat.cast_one]; ring
    have hδ : 0 ≤ (q-p)/(n : ℝ) := div_nonneg (sub_nonneg.2 hpq) hn'
    have hi : (q-p)/(n : ℝ) ≤ 1 := (div_le_one hn₀).2 hn₁.le
    simpa only [he] using arc_chord_lower O v (s := u i) (t := u (i+1))
      (by rwa [he]) (by rwa [he])
  simp only [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at hsum
  have hsum' := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hsum
  have hl : ∑ _i ∈ Finset.range n, ‖v‖ * ((q-p)/n - ((q-p)/n)^2) ≤
      (eVariationOn (arcAt O v) (Icc p q)).toReal :=
    (Finset.sum_le_sum (fun i _ => hchord i)).trans hsum'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (n : ℝ) * (‖v‖ * ((q-p)/n - ((q-p)/n)^2)) =
      ‖v‖*(q-p) - ‖v‖*(q-p)^2/n by field_simp [hn₀.ne']; ring] at hl
  have herr := (div_lt_iff₀ hn₀).2 ((div_lt_iff₀ hgap).1 hn₂ |>.trans_eq (mul_comm _ _))
  dsimp only [gap] at herr
  linarith only [hl, herr]

theorem length_arcPath (O v : ℂ) {p q : ℝ} (hpq : p ≤ q) :
    length (arcPath O v p q).toContinuousMap = ENNReal.ofReal (‖v‖ * (q-p)) := by
  rw [length_eq_variation_extend, ← variation_arcAt O v hpq]
  let f (t : ℝ) := p+(q-p)*t
  have hf : Monotone f := fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (sub_nonneg.2 hpq)) p
  have he : EqOn (arcPath O v p q).extend (arcAt O v ∘ f) (Icc 0 1) := by
    intro t ht
    rw [Path.extend_extends _ ht]
    rfl
  rw [eVariationOn.eq_of_eqOn he, eVariationOn.comp_eq_of_monotoneOn _ _ (hf.monotoneOn _)]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(by simpa only [f, mul_zero, add_zero] using hf ht.1),
      (by simpa [f] using hf ht.2)⟩
  · intro x hx
    rcases eq_or_lt_of_le hpq with heq | hlt
    · have hx' : x = p := le_antisymm (hx.2.trans heq.ge) hx.1
      exact ⟨0, by constructor <;> norm_num, by simp [f,hx']⟩
    · have hd := sub_pos.2 hlt
      refine ⟨(x-p)/(q-p), ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le, (div_le_one hd).2 ?_⟩, ?_⟩
      · linarith only [hx.2]
      · dsimp [f]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']
        ring

theorem length_path_symm {A B : ℂ} (P : Path A B) :
    length P.symm.toContinuousMap = length P.toContinuousMap := by
  simp only [length_eq_variation_extend]
  rw [eVariationOn.eq_of_eqOn (show EqOn P.symm.extend (P.extend ∘ (1 - ·)) (Icc 0 1)
      from fun t _ => P.extend_symm_apply t),
    eVariationOn.comp_eq_of_antitoneOn _ _
      ((show Antitone (fun t : ℝ => 1-t) from fun _ _ h => sub_le_sub_left h 1).antitoneOn _)]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (0 : ℝ) ≤ 1-t ∧ 1-t ≤ 1
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  · intro hx
    exact ⟨1-x, ⟨by linarith only [hx.2], by linarith only [hx.1]⟩, by ring⟩

end Bellman.SO2
