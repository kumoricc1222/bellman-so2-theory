import Bellman.Analysis.Compact
import Bellman.Analysis.Variation

open Set
open scoped ENNReal
namespace Bellman.Analysis
open Bellman.SO2

noncomputable def initial (γ : Curve) (t : unitInterval) : ℝ :=
  (eVariationOn (γ : unitInterval → ℂ) (Icc 0 t)).toReal

private theorem initial_finite {γ : Curve} (hγ : Rectifiable γ) (t : unitInterval) :
    eVariationOn (γ : unitInterval → ℂ) (Icc 0 t) ≠ ⊤ :=
  ne_top_of_le_ne_top hγ (eVariationOn.mono _ (subset_univ _))

theorem initial_zero (γ : Curve) : initial γ 0 = 0 := by
  simp [initial, eVariationOn.subsingleton]

theorem initial_one (γ : Curve) : initial γ 1 = (length γ).toReal := by
  have hi : Icc (0 : unitInterval) 1 = univ := by
    ext x
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨bot_le, le_top⟩
  simp [initial, hi, length]

theorem initial_variation_add {γ : Curve} (hγ : Rectifiable γ) {s t : unitInterval} (hst : s ≤ t) :
    initial γ s + (eVariationOn (γ : unitInterval → ℂ) (Icc s t)).toReal = initial γ t := by
  have hst' : eVariationOn (γ : unitInterval → ℂ) (Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ (eVariationOn.mono _ (subset_univ _))
  have ha := eVariationOn.Icc_add_Icc (γ : unitInterval → ℂ) (s := univ)
    (a := 0) (b := s) (c := t) (by exact bot_le) hst (mem_univ _)
  simp only [univ_inter] at ha
  unfold initial
  rw [← ENNReal.toReal_add (initial_finite hγ s) hst', ha]

theorem initial_dist {γ : Curve} (hγ : Rectifiable γ) (s t : unitInterval) :
    dist (γ s) (γ t) ≤ |initial γ s - initial γ t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have h := eVariationOn.edist_le (γ : unitInterval → ℂ)
    (show s ∈ Icc s t from ⟨le_rfl, hst⟩) (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
  have hf : eVariationOn (γ : unitInterval → ℂ) (Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ (eVariationOn.mono _ (subset_univ _))
  have hd := ENNReal.toReal_mono hf h
  rw [← dist_edist] at hd
  have ha := initial_variation_add hγ hst
  have hn := ENNReal.toReal_nonneg (a := eVariationOn (γ : unitInterval → ℂ) (Icc s t))
  rw [abs_of_nonpos (by linarith : initial γ s - initial γ t ≤ 0)]
  linarith

private theorem initial_bounds (γ : Curve) (hγ : Rectifiable γ) (t : unitInterval) :
    initial γ t ∈ Icc 0 (length γ).toReal := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_mono hγ (eVariationOn.mono _ (subset_univ _))

private theorem initial_surj (γ : Curve) (hγ : Rectifiable γ) {x : ℝ}
    (hx : x ∈ Icc 0 (length γ).toReal) : ∃ t, initial γ t = x := by
  have hc : Continuous (initial γ) := continuous_initial γ hγ
  have hm := isPreconnected_univ.intermediate_value
    (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)) hc.continuousOn
  rw [initial_zero, initial_one] at hm
  obtain ⟨t, _, ht⟩ := hm hx
  exact ⟨t, ht⟩

private noncomputable def retrace (γ : Curve) (x : ℝ) : ℂ :=
  γ (Function.invFun (initial γ) x)

private theorem retrace_at (γ : Curve) (hγ : Rectifiable γ) (t : unitInterval) :
    retrace γ (initial γ t) = γ t := by
  have he : initial γ (Function.invFun (initial γ) (initial γ t)) = initial γ t :=
    Function.invFun_eq ⟨t, rfl⟩
  have hd := initial_dist hγ (Function.invFun (initial γ) (initial γ t)) t
  rw [he, sub_self, abs_zero] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

private theorem retrace_dist (γ : Curve) (hγ : Rectifiable γ) {x y : ℝ}
    (hx : x ∈ Icc 0 (length γ).toReal) (hy : y ∈ Icc 0 (length γ).toReal) :
    dist (retrace γ x) (retrace γ y) ≤ |x-y| := by
  have hx' := Function.invFun_eq (initial_surj γ hγ hx)
  have hy' := Function.invFun_eq (initial_surj γ hγ hy)
  simpa only [retrace, hx', hy'] using
    initial_dist hγ (Function.invFun (initial γ) x) (Function.invFun (initial γ) y)

theorem represent (γ : Curve) (hγ : length γ ≤ 1) :
    ∃ η ∈ normalized, ∃ t : ℂ, range η = (fun p => p+t) '' range γ := by
  have hr : Rectifiable γ := ne_top_of_le_ne_top (by simp) hγ
  let L := (length γ).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hL' : L ≤ 1 := by
    simpa [L] using ENNReal.toReal_mono (by simp) hγ
  let v : unitInterval → ℂ := fun u => retrace γ (L * (u : ℝ))
  have hv (u : unitInterval) : L * (u : ℝ) ∈ Icc 0 (length γ).toReal :=
    ⟨mul_nonneg hL u.property.1, by
      change L * (u : ℝ) ≤ L
      simpa using mul_le_mul_of_nonneg_left u.property.2 hL⟩
  have hl : LipschitzWith 1 v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := retrace_dist γ hr (hv x) (hv y)
    change dist (v x) (v y) ≤ |L * (x : ℝ) - L * (y : ℝ)| at hd
    have he : |L * (x : ℝ) - L * (y : ℝ)| ≤ dist x y := by
      change |L * (x : ℝ) - L * (y : ℝ)| ≤ |(x : ℝ) - (y : ℝ)|
      rw [← mul_sub, abs_mul, abs_of_nonneg hL]
      exact mul_le_of_le_one_left (abs_nonneg _) hL'
    simpa using hd.trans he
  have hrange : range v = range γ := by
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨u, rfl⟩
      have hu := initial_bounds γ hr u
      by_cases h0 : L = 0
      · have hu0 : initial γ u = 0 := by
          change initial γ u ∈ Icc 0 L at hu
          rw [h0] at hu
          exact le_antisymm hu.2 hu.1
        refine ⟨0, ?_⟩
        change retrace γ (L * (0 : ℝ)) = γ u
        rw [mul_zero, ← hu0, retrace_at γ hr u]
      · have hp : 0 < L := lt_of_le_of_ne hL (Ne.symm h0)
        let x : unitInterval := ⟨initial γ u / L,
          ⟨div_nonneg hu.1 hL, (div_le_one hp).mpr hu.2⟩⟩
        refine ⟨x, ?_⟩
        change retrace γ (L * (initial γ u / L)) = γ u
        rw [mul_div_cancel₀ _ h0, retrace_at γ hr u]
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let η : Curve := ⟨fun u => v u - v m, hl.continuous.sub continuous_const⟩
  have hn : η ∈ normalized := by
    refine ⟨?_, ?_⟩
    · change v m - v m = 0
      exact sub_self _
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (v x - v m) (v y - v m) ≤ _
      rw [dist_sub_right]
      exact hl.dist_le_mul x y
  refine ⟨η, hn, -(v m), ?_⟩
  rw [← hrange]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨v u, ⟨u, rfl⟩, by change v u + -v m = v u - v m; exact (sub_eq_add_neg _ _).symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, sub_eq_add_neg _ _⟩

end Bellman.Analysis



