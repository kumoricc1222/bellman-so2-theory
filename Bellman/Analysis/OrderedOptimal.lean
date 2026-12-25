import Bellman.Triangle.OptimalLimit
import Mathlib.Topology.ContinuousMap.Algebra

open Set Bellman.SO2 Bellman.Analysis Filter Topology
noncomputable section
namespace Bellman.General.Forest

/-- The original clock factors through normalized accumulated length.
The same translation works at every time including pauses and self-intersections. -/
theorem ordered_normalization (T : Forest) (γ : Curve) (hr : Rectifiable γ)
    (he : T.escapes (range γ)) (hl : (length γ).toReal = T.E) :
    ∃ (v : Curve) (s : unitInterval → unitInterval) (p : ℂ),
      v ∈ normalized ∧ T.m (range v) = T.D ∧ Continuous s ∧ Monotone s ∧
      Function.Surjective s ∧ (∀ t, (s t : ℝ) = initial γ t / T.E) ∧
      ∀ t, scale T.E v (s t) = γ t - p := by
  have ep : 0 < T.E := by rw [T.existence.2.1]; exact div_pos T.pos T.existence.1
  obtain ⟨hc,hm,hi,P,hP,hf,_⟩ := arc_parameter γ hr
  rw [hl] at hi
  have bounds (t : unitInterval) : initial γ t ∈ Icc 0 T.E := by
    rw [← hi]; exact mem_range_self _
  let s (t : unitInterval) : unitInterval := ⟨initial γ t / T.E,
    div_nonneg (bounds t).1 ep.le,(div_le_one ep).mpr (bounds t).2⟩
  have sur : Function.Surjective s := by
    intro u
    have hu : T.E * (u : ℝ) ∈ range (initial γ) := by
      rw [hi]
      exact ⟨mul_nonneg ep.le u.property.1,mul_le_of_le_one_right ep.le u.property.2⟩
    obtain ⟨t,ht⟩ := hu
    refine ⟨t,Subtype.ext ?_⟩
    change initial γ t / T.E = (u : ℝ)
    rw [ht,mul_div_cancel_left₀ _ ep.ne']
  let p := P (T.E * (1/2))
  let g (t : unitInterval) := T.E⁻¹ • (P (T.E * (t : ℝ)) - p)
  have lip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have d := hP.dist_le_mul (T.E * (x : ℝ)) (T.E * (y : ℝ))
    rw [NNReal.coe_one,one_mul,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ep] at d
    unfold g
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ep),← dist_eq_norm,NNReal.coe_one,one_mul,inv_mul_le_iff₀ ep]
    exact d
  let v : Curve := ⟨g,lip.continuous⟩
  have hn : v ∈ normalized := by
    refine ⟨?_,lip⟩
    change T.E⁻¹ • (p-p) = 0
    simp
  have fac (t : unitInterval) : scale T.E v (s t) = γ t - p := by
    change T.E • T.E⁻¹ • (P (T.E * (initial γ t / T.E)) - p) = _
    rw [smul_inv_smul₀ ep.ne',mul_div_cancel₀ _ ep.ne']
    exact congrArg (fun x => x - p) (congrFun hf t)
  refine ⟨v,s,p,hn,?_,(hc.div_const _).subtype_mk _,
    fun _ _ h => div_le_div_of_nonneg_right (hm h) ep.le,sur,fun _ => rfl,fac⟩
  have eq : range (scale T.E v) = (fun x => x + -p) '' range γ := by
    rw [← range_comp]
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨t,rfl⟩ := sur u
      exact ⟨t,(sub_eq_add_neg _ _).symm.trans (fac t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨s t,(fac t).trans (sub_eq_add_neg _ _)⟩
  obtain ⟨_,_,_,mx⟩ := T.maximum
  apply (mx v hn).antisymm
  have a := (T.criterion (isCompact_range γ.continuous) (range_nonempty _)).mp he
  rw [← T.translate_score γ (-p),← eq,T.scale_score v ep.le] at a
  apply (mul_le_mul_left ep).mp
  rw [show T.E * T.D = T.R by rw [T.existence.2.1,div_mul_cancel₀ _ T.existence.1.ne']]
  exact a

theorem rescale_maximizer (T : Forest) {η : Curve} (hn : η ∈ normalized)
    (hm : T.m (range η) = T.D) :
    Rectifiable (scale T.E η) ∧ T.escapes (range (scale T.E η)) ∧
      (length (scale T.E η)).toReal = T.E := by
  have ep : 0 < T.E := by rw [T.existence.2.1]; exact div_pos T.pos T.existence.1
  refine ⟨scale_rect (normalized_rect hn) ep,?_,?_⟩
  · apply (T.criterion (isCompact_range (scale T.E η).continuous) (range_nonempty _)).mpr
    rw [T.scale_score η ep.le,hm,T.existence.2.1,div_mul_cancel₀ _ T.existence.1.ne']
  · rw [scale_real η ep,T.sharp_normalized hn hm,mul_one]

theorem any_maximizer_limit (T : Forest) (F : ℕ → Forest) (v : ℕ → Curve) (η : Curve)
    (hf : Tendsto (fun n => (F n).discrepancy T) atTop (𝓝 0))
    (hn : ∀ n, v n ∈ normalized) (hm : ∀ n, (F n).m (range (v n)) = (F n).D)
    (lim : Tendsto v atTop (𝓝 η)) : η ∈ normalized ∧ T.m (range η) = T.D := by
  obtain ⟨u,hu,he,φ,hφ,hl⟩ := T.limit_maximizer F v hf hn hm
  rw [tendsto_nhds_unique (lim.comp hφ.tendsto_atTop) hl]
  exact ⟨hu,he⟩

theorem tendsto_E_of_discrepancy (T : Forest) (F : ℕ → Forest)
    (hf : Tendsto (fun n => (F n).discrepancy T) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).E) atTop (𝓝 T.E) := by
  have pair (f : Forest → ℂ) (h : ∀ n, ‖f (F n)-f T‖ ≤ 2 * (F n).discrepancy T) :
      Tendsto (fun n => f (F n)) atTop (𝓝 (f T)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) h (by simpa using hf.const_mul (2:ℝ))
  have hu := pair Forest.u (by
    intro n; unfold discrepancy
    linarith [norm_nonneg ((F n).v-T.v),norm_nonneg ((F n).w-T.w)])
  have hv := pair Forest.v (by
    intro n; unfold discrepancy
    linarith [norm_nonneg ((F n).u-T.u),norm_nonneg ((F n).w-T.w)])
  have hr : Tendsto (fun n => (F n).R) atTop (𝓝 T.R) := by
    simp_rw [← Forest.independent]
    have c : Continuous (fun p : ℂ × ℂ => det p.1 p.2) := by unfold det; fun_prop
    exact (c.tendsto (T.u,T.v)).comp (hu.prodMk_nhds hv)
  have hd : Tendsto (fun n => (F n).D) atTop (𝓝 T.D) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (F n).stability T) hf
  simp_rw [show ∀ S : Forest, S.E = S.R/S.D from fun S => S.existence.2.1]
  exact hr.div hd T.existence.1.ne'

theorem ordered_optimal_subsequence (T : Forest) (F : ℕ → Forest) (γ : ℕ → Curve)
    (hf : Tendsto (fun n => (F n).discrepancy T) atTop (𝓝 0))
    (hr : ∀ n, Rectifiable (γ n)) (he : ∀ n, (F n).escapes (range (γ n)))
    (hl : ∀ n, (length (γ n)).toReal = (F n).E) :
    ∃ (v : ℕ → Curve) (s : ℕ → unitInterval → unitInterval) (p : ℕ → ℂ)
      (η : Curve) (φ : ℕ → ℕ),
      (∀ n, v n ∈ normalized ∧ (F n).m (range (v n)) = (F n).D ∧
        Continuous (s n) ∧ Monotone (s n) ∧ Function.Surjective (s n) ∧
        (∀ t, (s n t : ℝ) = initial (γ n) t / (F n).E) ∧
        ∀ t, scale (F n).E (v n) (s n t) = γ n t - p n) ∧
      StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 η) ∧
      Tendsto (fun k => scale (F (φ k)).E (v (φ k))) atTop (𝓝 (scale T.E η)) ∧
      η ∈ normalized ∧ T.m (range η) = T.D ∧ Rectifiable (scale T.E η) ∧
      T.escapes (range (scale T.E η)) ∧ (length (scale T.E η)).toReal = T.E := by
  have hE := T.tendsto_E_of_discrepancy F hf
  choose v s p h using fun n => (F n).ordered_normalization _ (hr n) (he n) (hl n)
  obtain ⟨η,hn,hm,φ,hφ,lim⟩ := T.limit_maximizer F v hf (fun n => (h n).1)
    (fun n => (h n).2.1)
  exact ⟨v,s,p,η,φ,h,hφ,lim,(hE.comp hφ.tendsto_atTop).smul lim,hn,hm,
    T.rescale_maximizer hn hm⟩

theorem glue_endpoint {P : Type*} [TopologicalSpace P] (F : P → Forest)
    (a : Continuous (fun p => (F p).A)) (b : Continuous (fun p => (F p).B))
    (c : Continuous (fun p => (F p).C)) (f : P → ℝ) (S : Set P) (x : P)
    [NeBot (𝓝[S] x)] (hf : ∀ p ∈ S, f p = (F p).E) {L : ℝ}
    (hL : Tendsto f (𝓝[S] x) (𝓝 L)) : L = (F x).E :=
  tendsto_nhds_unique hL (glue F a b c f S x hf)

/-- A continuous family of nondegenerate triples can change its
ordering between components. Sort locally by determinant sign. -/
theorem orient_continuous_family {P : Type*} [TopologicalSpace P] {a b c : P → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hne : ∀ p, det (b p - a p) (c p - a p) ≠ 0) :
    ∃ F : P → Forest,
      (∀ p, ({(F p).A,(F p).B,(F p).C} : Set ℂ) = {a p,b p,c p} ∧
        (F p).R = |det (b p - a p) (c p - a p)|) ∧
      Continuous (fun p => (F p).A) ∧ Continuous (fun p => (F p).B) ∧
      Continuous (fun p => (F p).C) ∧ Continuous (fun p => (F p).D) ∧
      Continuous (fun p => (F p).E) := by
  let d (p : P) := det (b p - a p) (c p - a p)
  have hd : Continuous d := by unfold d det; fun_prop
  let pick (x y : P → ℂ) (p : P) := if 0 < d p then x p else y p
  have cp (x y : P → ℂ) (hx : Continuous x) (hy : Continuous y) :
      Continuous (pick x y) := by
    rw [continuous_iff_continuousAt]
    intro p
    rcases lt_or_gt_of_ne (hne p) with n|n
    · apply hy.continuousAt.congr_of_eventuallyEq
      filter_upwards [(hd.tendsto p).eventually (gt_mem_nhds n)] with q hq
      exact if_neg (not_lt.mpr (le_of_lt hq))
    · apply hx.continuousAt.congr_of_eventuallyEq
      filter_upwards [(hd.tendsto p).eventually (lt_mem_nhds n)] with q hq
      exact if_pos hq
  have eq (p : P) : det (pick b c p - a p) (pick c b p - a p) = |d p| := by
    rcases lt_or_gt_of_ne (hne p) with n|n
    · rw [abs_of_neg n]
      change d p < 0 at n
      simp only [pick,if_neg (not_lt.mpr n.le)]
      unfold det
      ring
    · simp only [pick,if_pos n,abs_of_pos n,d]
  let F (p : P) : Forest := ⟨a p,pick b c p,pick c b p,by
    rw [eq]; exact abs_pos.mpr (hne p)⟩
  have B : Continuous (fun p => (F p).B) := cp _ _ hb hc
  have C : Continuous (fun p => (F p).C) := cp _ _ hc hb
  refine ⟨F,fun p => ⟨?_,eq p⟩,ha,B,C,continuous_D F ha B C,continuous_E F ha B C⟩
  by_cases h : 0 < d p
  · simp [F,pick,h]
  · simp [F,pick,h,Set.pair_comm]

theorem continuous_discrepancy {P : Type*} [TopologicalSpace P] (F : P → Forest)
    (a : Continuous (fun p => (F p).A)) (b : Continuous (fun p => (F p).B))
    (c : Continuous (fun p => (F p).C)) (x : P) :
    Tendsto (fun p => (F p).discrepancy (F x)) (𝓝 x) (𝓝 0) := by
  have cont : Continuous (fun p => (F p).discrepancy (F x)) := by
    have j (z : ℂ) : J z = Complex.I*z := by apply Complex.ext <;> simp [J]
    simp only [discrepancy,w,u,v,j]
    fun_prop
  simpa only [show (F x).discrepancy (F x) = 0 by simp [discrepancy]] using cont.tendsto x

end Bellman.General.Forest
