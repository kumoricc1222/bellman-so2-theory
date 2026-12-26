import Bellman.SO2.ArcForce
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A uniform angular mesh replaces an arc force by exact chord vectors
assigned to midpoint support directions. Their total scalar mass converges
to the angular width. -/

namespace Bellman.SO2

open Set Filter
open scoped Topology

noncomputable def meshAngle (p q : ℝ) (n i : ℕ) : ℝ :=
  p + (i : ℝ)*((q-p)/(n+1))

noncomputable def meshMidpoint (p q : ℝ) (n i : ℕ) : ℝ :=
  (meshAngle p q n i+meshAngle p q n (i+1))/2

noncomputable def meshWeight (p q : ℝ) (n : ℕ) : ℝ :=
  2*Real.sin ((q-p)/(2*(n+1)))

theorem meshAngle_zero (p q : ℝ) (n : ℕ) : meshAngle p q n 0 = p := by simp [meshAngle]

theorem meshAngle_last (p q : ℝ) (n : ℕ) : meshAngle p q n (n+1) = q := by
  unfold meshAngle
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  ring

theorem meshAngle_mono {p q : ℝ} (h : p ≤ q) (n : ℕ) : Monotone (meshAngle p q n) := by
  intro i j hij
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hij)
    (div_nonneg (sub_nonneg.2 h) (by positivity))) _

theorem meshMidpoint_mem {p q : ℝ} (h : p < q) (n : ℕ) (i : Fin (n+1)) :
    meshMidpoint p q n i.val ∈ Ioo p q := by
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  have hil : (i.val : ℝ) < (n : ℝ)+1 := by exact_mod_cast i.isLt
  have hm : 0 < (q-p)/((n : ℝ)+1) := div_pos (sub_pos.2 h) hn
  have h₀ := mul_nonneg hi hm.le
  have h₁ := mul_lt_mul_of_pos_right hil hm
  rw [mul_div_cancel₀ _ hn.ne'] at h₁
  unfold meshMidpoint meshAngle
  push_cast
  constructor <;> linarith only [h₀,h₁,hm,
    mul_le_mul_of_nonneg_right (show (i.val : ℝ)+1 ≤ (n : ℝ)+1 by exact_mod_cast i.isLt) hm.le,
    mul_div_cancel₀ (q-p) hn.ne']

theorem meshWeight_nonneg {p q : ℝ} (hpq : p ≤ q) (hwidth : q-p ≤ Real.pi/2) (n : ℕ) :
    0 ≤ meshWeight p q n := by
  apply mul_nonneg (by norm_num)
  apply Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (sub_nonneg.2 hpq) (by positivity))
  apply (div_le_iff₀ (by positivity)).2
  have hp : 0 ≤ Real.pi*(n : ℝ) := by positivity
  nlinarith only [hp,hwidth,Real.pi_pos]

theorem meshWeight_total_le {p q : ℝ} (hpq : p ≤ q) (n : ℕ) :
    ((n : ℝ)+1)*meshWeight p q n ≤ q-p := by
  have hn : (0 : ℝ) < (2*((n : ℝ)+1)) := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.sin_le (div_nonneg (sub_nonneg.2 hpq) hn.le)) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at h
  simpa only [meshWeight, ← mul_assoc, mul_comm ((n : ℝ)+1) 2] using h

theorem meshChord (p q : ℝ) (n i : ℕ) :
    tangent (meshAngle p q n (i+1)) - tangent (meshAngle p q n i) =
      -(meshWeight p q n) • cis (meshMidpoint p q n i) := by
  rw [tangent_chord]
  unfold meshMidpoint meshWeight
  have he : (meshAngle p q n (i+1)-meshAngle p q n i)/2 = (q-p)/(2*(n+1)) := by
    unfold meshAngle
    push_cast
    have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
    field_simp
    ring
  rw [he]

theorem sum_meshChords (p q : ℝ) (n : ℕ) :
    ∑ i : Fin (n+1), meshWeight p q n • cis (meshMidpoint p q n i.val) = tangent p-tangent q := by
  have he (i : ℕ) : meshWeight p q n • cis (meshMidpoint p q n i) =
      tangent (meshAngle p q n i)-tangent (meshAngle p q n (i+1)) := by
    rw [← neg_neg (meshWeight p q n), neg_smul, ← meshChord, neg_sub]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => tangent (meshAngle p q n i) -
    tangent (meshAngle p q n (i+1))), Finset.sum_range_sub',meshAngle_zero,meshAngle_last]

theorem mesh_arc_norm {p q : ℝ} (hpq : p ≤ q) (hwidth : q-p ≤ Real.pi/2) (n : ℕ)
    (use : Fin (n+1) → Bool) :
    ‖tangent p - ∑ i : Fin (n+1), (if use i then meshWeight p q n else 0)
      • cis (meshMidpoint p q n i.val)‖ ≤ 1 := by
  let c (i : ℕ) : ℝ := if hi : i < n+1 then if use ⟨i,hi⟩ then 1 else 0 else 0
  have hc (i : ℕ) (hi : i < n+1) : c i ∈ Icc (0 : ℝ) 1 := by
    cases he : use ⟨i,hi⟩ <;> norm_num [c,hi,he]
  have hr := initial_arc_force_le ((meshAngle_mono hpq n).monotoneOn (Iic (n+1)))
    (show meshAngle p q n (n+1)-meshAngle p q n 0 ≤ Real.pi/2 by
      rwa [meshAngle_last,meshAngle_zero]) hc
  rw [meshAngle_zero] at hr
  simp_rw [meshChord,neg_smul,smul_neg,Finset.sum_neg_distrib,← sub_eq_add_neg,smul_smul] at hr
  rw [← Fin.sum_univ_eq_sum_range (fun i => (c i*meshWeight p q n) • cis (meshMidpoint p q n i))] at hr
  have he (i : Fin (n+1)) : c i * meshWeight p q n = if use i then meshWeight p q n else 0 := by
    cases he : use i <;> simp [c,i.isLt,he]
  simpa only [he] using hr

theorem mesh_mass_tendsto {p q : ℝ} (hpq : p < q) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)*meshWeight p q n) atTop (𝓝 (q-p)) := by
  let w (n : ℕ) : ℝ := (q-p)/(2*((n : ℝ)+1))
  have hpos (n : ℕ) : 0 < w n := div_pos (sub_pos.2 hpq) (by positivity)
  have hden : Tendsto (fun n : ℕ => 2*((n : ℝ)+1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun r => ⟨⌈r⌉₊, fun n hn => by
      have h₁ := Nat.le_ceil r
      have h₂ : (↑⌈r⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      have h₃ : (0 : ℝ) ≤ n := by positivity
      linarith only [h₁,h₂,h₃]⟩
  have h0 : Tendsto w atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have h0' : Tendsto w atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,Filter.Eventually.of_forall (fun i => (hpos i).ne')⟩
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have h1 : Tendsto (fun n => (w n)⁻¹*Real.sin (w n)) atTop (𝓝 1) := by
    simpa only [zero_add,Real.sin_zero,sub_zero,smul_eq_mul,Real.cos_zero,Function.comp_def]
      using h.comp h0'
  have h2 (n : ℕ) : ((n : ℝ)+1)*meshWeight p q n = (q-p)* ((w n)⁻¹*Real.sin (w n)) := by
    unfold meshWeight w
    field_simp [ne_of_gt (sub_pos.2 hpq),show (n : ℝ)+1 ≠ 0 by positivity]
    ring
  simp_rw [h2]
  simpa only [mul_one] using tendsto_const_nhds.mul h1

end Bellman.SO2
