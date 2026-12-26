import Bellman.RightPilot.SelectionMax

open Set Filter
open scoped Topology

namespace Bellman.RightPilot.Selection

/-- Near a fixed parameter, no previously strictly inferior function can
    overtake all the maximizers. -/
theorem nearby_active {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (x : ℝ) (c : ι) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i x < f c x → f i y < f c y := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : f i x < f c x
  · exact ((hf i).continuousAt.eventually_lt (hf c).continuousAt h).mono
      (fun _ hy _ => hy)
  · exact Filter.Eventually.of_forall (fun _ hi => (h hi).elim)

/-- The last parameter at which an unvisited vertex wins. The strict
    endpoint hypothesis keeps this parameter away from the right boundary. -/
theorem last_unvisited {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (U : ι → Prop) [DecidablePred U] {θ : ℝ} (hθ : 0 ≤ θ)
    (i : ι) (hi : U i) (hi0 : ∀ j, f j 0 ≤ f i 0)
    (hθv : ∀ i, U i → ∃ j, f i θ < f j θ) :
    ∃ σ ∈ Icc (0 : ℝ) θ, σ < θ ∧ ∃ c, U c ∧ (∀ j, f j σ ≤ f c σ) ∧
      ∀ τ ∈ Ioc σ θ, ∀ i, U i → ∃ j, f i τ < f j τ := by
  classical
  let S : Set ℝ := Icc 0 θ ∩ ⋃ i : {i // U i}, {x | ∀ j, f j x ≤ f i x}
  have hc : IsClosed S := by
    apply isClosed_Icc.inter
    apply isClosed_iUnion_of_finite
    intro i
    have he : {x | ∀ j, f j x ≤ f i x} = ⋂ j, {x | f j x ≤ f i x} := by ext x; simp
    rw [he]
    exact isClosed_iInter (fun j => isClosed_le (hf j) (hf i))
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hc (fun _ h => h.1)
  have hn : S.Nonempty := ⟨0, ⟨⟨le_rfl, hθ⟩, mem_iUnion.mpr ⟨⟨i, hi⟩, hi0⟩⟩⟩
  obtain ⟨σ, hσ, hmax⟩ := hs.exists_isGreatest hn
  obtain ⟨c, hc'⟩ := mem_iUnion.mp hσ.2
  have hlt : σ < θ := lt_of_le_of_ne hσ.1.2 (by
    intro e
    obtain ⟨j, hj⟩ := hθv c c.property
    rw [← e] at hj
    exact (not_lt_of_ge (hc' j)) hj)
  refine ⟨σ, hσ.1, hlt, c, c.property, hc', ?_⟩
  intro τ hτ i hi
  by_contra! h
  have ht : τ ∈ S := ⟨⟨hσ.1.1.trans hτ.1.le, hτ.2⟩,
    mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩⟩
  exact (not_le_of_gt hτ.1) (hmax ht)

/-- A directed crossing, with a later parameter witnessing the strict
    improvement. The two selected functions are both globally active at σ. -/
theorem directed_max {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (U : ι → Prop) [DecidablePred U] {θ : ℝ} (hθ : 0 ≤ θ)
    (i : ι) (hi : U i) (hi0 : ∀ j, f j 0 ≤ f i 0)
    (hθv : ∀ i, U i → ∃ j, f i θ < f j θ) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ τ ∈ Ioc σ θ, τ - σ < Real.pi ∧
      ∃ c d, U c ∧ ¬ U d ∧ (∀ j, f j σ ≤ f c σ) ∧
        f c σ = f d σ ∧ f c τ < f d τ := by
  obtain ⟨σ, hσ, hlt, c, hc, hmax, hright⟩ :=
    last_unvisited f hf U hθ i hi hi0 hθv
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp (nearby_active f hf σ c)
  obtain ⟨τ, hστ, hτ⟩ := exists_between
    (lt_min hlt (lt_add_of_pos_right σ (lt_min hε Real.pi_pos)))
  have hτθ : τ ≤ θ := (lt_of_lt_of_le hτ (min_le_left _ _)).le
  have hτs : τ - σ < min ε Real.pi := by
    have := lt_of_lt_of_le hτ (min_le_right _ _)
    linarith
  have hnear := heps (show dist τ σ < ε by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hστ)]
    exact hτs.trans_le (min_le_left _ _))
  haveI : Nonempty ι := ⟨c⟩
  obtain ⟨d, _, hd⟩ := Finset.univ.exists_max_image (fun i => f i τ) Finset.univ_nonempty
  have hd' (j : ι) : f j τ ≤ f d τ := hd j (Finset.mem_univ _)
  have hdc : f c σ ≤ f d σ := by
    by_contra! h
    exact (not_lt_of_ge (hd' c)) (hnear d h)
  have hdc' : f c σ = f d σ := le_antisymm hdc (hmax d)
  have hdU : ¬ U d := by
    intro h
    obtain ⟨j, hj⟩ := hright τ ⟨hστ, hτθ⟩ d h
    exact (not_lt_of_ge (hd' j)) hj
  obtain ⟨j, hj⟩ := hright τ ⟨hστ, hτθ⟩ c hc
  exact ⟨σ, hσ, τ, ⟨hστ, hτθ⟩, hτs.trans_le (min_le_right _ _),
    c, d, hc, hdU, hmax, hdc', hj.trans_le (hd' j)⟩

open Bellman.SO2

theorem dot_rotate (δ : ℝ) (u v : ℂ) :
    dot (cis δ * u) v = Real.cos δ * dot u v +
      Real.sin δ * dot (Complex.I * u) v := by
  unfold dot
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    cis_re, cis_im]
  ring

/-- A tie reached from a strictly inferior earlier angle has the
    required strict tangent order, even if the tie is at the right endpoint. -/
theorem tangent_of_past {n c d : ℂ} {τ σ : ℝ}
    (hστ : τ < σ) (hπ : σ - τ < Real.pi)
    (he : dot (cis (Real.pi + σ) * n) c = dot (cis (Real.pi + σ) * n) d)
    (hl : dot (cis (Real.pi + τ) * n) d < dot (cis (Real.pi + τ) * n) c) :
    dot (Complex.I * (cis (Real.pi + σ) * n)) c <
      dot (Complex.I * (cis (Real.pi + σ) * n)) d := by
  have hr : cis (Real.pi + τ) * n = cis (-(σ - τ)) * (cis (Real.pi + σ) * n) := by
    rw [← mul_assoc, ← cis_add, show -(σ - τ) + (Real.pi + σ) = Real.pi + τ by ring]
  rw [hr, dot_rotate (-(σ-τ)) _ d, dot_rotate (-(σ-τ)) _ c,
    Real.cos_neg, Real.sin_neg] at hl
  have hs : 0 < Real.sin (σ - τ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hστ) hπ
  rw [he] at hl
  nlinarith only [hl, hs]

/-- Select a cross-class supporting tie in chronological tangent order.
    At angle zero unvisited vertices strictly dominate visited ones.
    At θ a visited vertex maximizes, with arbitrary ties allowed. -/
theorem directed_angular {ι : Type*} [Fintype ι]
    (pts : ι → ℂ) (n : ℂ) (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (U : ι → Prop) [DecidablePred U]
    (i : ι) (hi : U i)
    (hi0 : ∀ j, dot (cis (Real.pi + 0) * n) (pts j) ≤ dot (cis (Real.pi + 0) * n) (pts i))
    (h0 : ∀ j, ¬ U j → ∃ l, dot (cis (Real.pi + 0) * n) (pts j) <
      dot (cis (Real.pi + 0) * n) (pts l))
    (d : ι) (hd : ¬ U d)
    (hdθ : ∀ j, dot (cis (Real.pi + θ) * n) (pts j) ≤ dot (cis (Real.pi + θ) * n) (pts d)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c d, U c ∧ ¬ U d ∧
      dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts d) ∧
      (∀ j, dot (cis (Real.pi + σ) * n) (pts j) ≤ dot (cis (Real.pi + σ) * n) (pts c)) ∧
      dot (Complex.I * (cis (Real.pi + σ) * n)) (pts c) <
        dot (Complex.I * (cis (Real.pi + σ) * n)) (pts d) := by
  classical
  let f (j : ι) (x : ℝ) := dot (cis (Real.pi + (θ - x)) * n) (pts j)
  have hf (j : ι) : Continuous (f j) := by
    have hh : Continuous (fun m : ℂ => dot m (pts j)) :=
      (continuous_dot (pts j)).congr (fun m => dot_comm (pts j) m)
    exact hh.comp ((continuous_cis.comp (by fun_prop)).mul continuous_const)
  have hf0 (j : ι) : f j 0 = dot (cis (Real.pi + θ) * n) (pts j) := by simp [f]
  have hfθ (j : ι) : f j θ = dot (cis (Real.pi + 0) * n) (pts j) := by simp [f]
  obtain ⟨s, hs, t, ht, hts, a, b, ha, hb, hab, he, hlt⟩ :=
    directed_max f hf (fun j => ¬ U j) hθ d hd
      (by simpa only [hf0] using hdθ)
      (by simpa only [hfθ] using (show ∀ j, ¬ U j → ∃ l,
        dot (cis (Real.pi + 0) * n) (pts j) < dot (cis (Real.pi + 0) * n) (pts l) from
          fun j hj => h0 j hj))
  have hb' : U b := by simpa using hb
  have hs' : θ - s ∈ Icc (0 : ℝ) θ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have he' : dot (cis (Real.pi + (θ-s)) * n) (pts b) =
      dot (cis (Real.pi + (θ-s)) * n) (pts a) := he.symm
  have hl' : dot (cis (Real.pi + (θ-t)) * n) (pts a) <
      dot (cis (Real.pi + (θ-t)) * n) (pts b) := hlt
  have hlt' := tangent_of_past (n := n) (c := pts b) (d := pts a)
    (τ := θ-t) (σ := θ-s) (by linarith [ht.1]) (by linarith [hts]) he' hl'
  exact ⟨θ-s, hs', b, a, hb', ha, he', fun j => (hab j).trans_eq he, hlt'⟩

/-- The two endpoints of the adaptive arc are genuine support vertices
    supplied by the original three-forest contact data. -/
theorem template_endpoint_support {z l q : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    {ys : List ℂ} {n : ℂ} {pt : Fin 25 → ℂ}
    (hp : ∀ i, pt i ∈ ys) (hc : S27.AtomicContacts z l q n {x | x ∈ ys} pt) :
    (∀ x ∈ ys, dot (cis (Real.pi + 0) * n) x ≤ dot (cis (Real.pi + 0) * n) (pt 12)) ∧
    (∀ x ∈ ys, dot (cis (Real.pi + S28.theta z) * n) x ≤
      dot (cis (Real.pi + S28.theta z) * n) (pt 15)) := by
  have h0 : S27.forestDirection z (S27.forestNormal z l q n 1) 0 =
      cis (Real.pi + 0) * n := by
    simp [S27.forestDirection, S27.forestNormal, S27.forestAngle]
  have h2 : S27.forestDirection z (S27.forestNormal z l q n 0) 2 =
      cis (Real.pi + S28.theta z) * n := by
    have hE : secondNormal (legA z) (legB z) = cis (S28.theta z + Real.pi) := by
      apply Complex.ext <;> simp [secondNormal, Real.cos_add, Real.sin_add,
        S28.theta_sin hz, S28.theta_cos hz]
    change secondNormal (legA z) (legB z) * (cis 0 * n) = _
    rw [hE, show cis 0 = 1 by simp [cis], one_mul, add_comm (S28.theta z) Real.pi]
  have e0 := hc.1 (1 : Fin 10) (0 : Fin 3)
  have e2 := hc.1 (0 : Fin 10) (2 : Fin 3)
  change dot _ (pt 12) = _ at e0
  change dot _ (pt 15) = _ at e2
  rw [h0] at e0
  rw [h2] at e2
  exact ⟨fun x hx => e0 ▸ dot_le_support (List.finite_toSet ys).isCompact hx _,
    fun x hx => e2 ▸ dot_le_support (List.finite_toSet ys).isCompact hx _⟩


/-- At the initial face either the unvisited contact is first in tangent
order, or it becomes the unique support under every sufficiently small
positive rotation. -/
theorem initial_face_dichotomy {K S : Set ℂ} (hS : S.Finite)
    (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ) {t : ℝ} {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxmax : SupportsOn S (cis t) x) (hymax : SupportsOn S (cis t) y) :
    dot (Complex.I * cis t) x < dot (Complex.I * cis t) y ∨
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, StrictSupportOn S (cis (t+ε)) x := by
  have hn : cis t ≠ 0 := by
    intro h
    have hh := norm_cis t
    rw [h, norm_zero] at hh
    norm_num at hh
  have heq : dot (cis t) y = dot (cis t) x :=
    (hxmax y hy).antisymm (hymax x hx)
  rcases lt_or_gt_of_ne (tangential_projection_ne hn hxy heq.symm) with h | h
  · exact Or.inl h
  · right
    obtain ⟨δ, hδ, hh⟩ := expose_support_edge_ends hS he hy hx hymax hxmax h
    exact ⟨δ, hδ, fun ε hε => (hh ε hε).2⟩

/-- Express the initial unit normal as a cis direction. -/
theorem unit_cis_arg {n : ℂ} (hn : ‖n‖ = 1) : cis n.arg = n := by
  have h := Complex.norm_mul_exp_arg_mul_I n
  rw [hn] at h
  simpa [cis] using h


private theorem shifted_normal (n : ℂ) (s t : ℝ) :
    cis (Real.pi + s) * (cis t * n) = cis (Real.pi + (s+t)) * n := by
  rw [← mul_assoc, ← cis_add, show Real.pi + s + t = Real.pi + (s+t) by ring]

/-- The endpoint-safe version of directed angular selection. A tie at
angle zero is resolved immediately when its tangent order is correct.
Otherwise the initial unvisited vertex is uniquely exposed just inside
the arc, and the directed selection is applied to the remaining arc. -/
theorem directed_angular_endpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set ℂ} (pts : ι → ℂ) (hinj : Function.Injective pts)
    (hext : ∀ j, pts j ∈ K.extremePoints ℝ)
    (n : ℂ) (hn : ‖n‖ = 1) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi)
    (U : ι → Prop) [DecidablePred U] (i : ι) (hi : U i)
    (hi0 : ∀ j, dot (cis (Real.pi + 0) * n) (pts j) ≤ dot (cis (Real.pi + 0) * n) (pts i))
    (d : ι) (hd : ¬ U d)
    (hdθ : ∀ j, dot (cis (Real.pi + θ) * n) (pts j) ≤ dot (cis (Real.pi + θ) * n) (pts d)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c d, U c ∧ ¬ U d ∧
      dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts d) ∧
      (∀ j, dot (cis (Real.pi + σ) * n) (pts j) ≤ dot (cis (Real.pi + σ) * n) (pts c)) ∧
      dot (Complex.I * (cis (Real.pi + σ) * n)) (pts c) <
        dot (Complex.I * (cis (Real.pi + σ) * n)) (pts d) := by
  classical
  by_cases hy : ∃ y, ¬ U y ∧
      ∀ j, dot (cis (Real.pi + 0) * n) (pts j) ≤ dot (cis (Real.pi + 0) * n) (pts y)
  · obtain ⟨y, hy, hy0⟩ := hy
    have hiy : pts i ≠ pts y := fun e => hy ((hinj e) ▸ hi)
    let t := Real.pi + n.arg
    have ht : cis t = cis (Real.pi + 0) * n := by
      dsimp [t]
      rw [cis_add, unit_cis_arg hn, add_zero]
    have hxmax : SupportsOn (Set.range pts) (cis t) (pts i) := by
      rintro _ ⟨j, rfl⟩
      simpa only [ht] using hi0 j
    have hymax : SupportsOn (Set.range pts) (cis t) (pts y) := by
      rintro _ ⟨j, rfl⟩
      simpa only [ht] using hy0 j
    obtain h | ⟨δ, hδ, hh⟩ := initial_face_dichotomy
      (Set.finite_range pts) (by rintro _ ⟨j, rfl⟩; exact hext j)
      (Set.mem_range_self i) (Set.mem_range_self y) hiy hxmax hymax
    · exact ⟨0, ⟨le_rfl, hθ.le⟩, i, y, hi, hy,
        (hy0 i).antisymm (hi0 y), hi0, by simpa only [ht] using h⟩
    · obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hδ hθ)
      have hεθ : ε < θ := hε'.trans_le (min_le_right _ _)
      have hs := hh ε ⟨hε, hε'.trans_le (min_le_left _ _)⟩
      have ht' : cis (t+ε) = cis (Real.pi + ε) * n := by
        dsimp [t]
        rw [show Real.pi + n.arg + ε = (Real.pi + ε) + n.arg by ring,
          cis_add, unit_cis_arg hn]
      have hstrict (j : ι) (hj : j ≠ i) :
          dot (cis (Real.pi + ε) * n) (pts j) <
            dot (cis (Real.pi + ε) * n) (pts i) := by
        exact ht' ▸ hs (pts j) (Set.mem_range_self j) (fun e => hj (hinj e))
      let n' := cis ε * n
      have hn' (s : ℝ) : cis (Real.pi + s) * n' = cis (Real.pi + (s+ε)) * n :=
        shifted_normal n s ε
      have hi' : ∀ j, dot (cis (Real.pi + 0) * n') (pts j) ≤
          dot (cis (Real.pi + 0) * n') (pts i) := by
        intro j
        rw [hn', zero_add]
        by_cases hj : j = i
        · subst j; exact le_rfl
        · exact (hstrict j hj).le
      have h0' : ∀ j, ¬ U j → ∃ l, dot (cis (Real.pi + 0) * n') (pts j) <
          dot (cis (Real.pi + 0) * n') (pts l) := by
        intro j hj
        refine ⟨i, ?_⟩
        rw [hn', zero_add]
        exact hstrict j (fun e => hj (e ▸ hi))
      have hθ' : 0 ≤ θ-ε := (sub_pos.mpr hεθ).le
      have hdθ' : ∀ j, dot (cis (Real.pi + (θ-ε)) * n') (pts j) ≤
          dot (cis (Real.pi + (θ-ε)) * n') (pts d) := by
        simpa only [hn', sub_add_cancel] using hdθ
      obtain ⟨σ, hσ, c, e, hc, he, heq, hm, htan⟩ :=
        directed_angular pts n' (θ-ε) hθ' (by linarith) U i hi hi' h0' d hd hdθ'
      refine ⟨σ+ε, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, c, e, hc, he, ?_, ?_, ?_⟩
      · simpa only [hn'] using heq
      · simpa only [hn'] using hm
      · simpa only [hn'] using htan
  · have h0 : ∀ j, ¬ U j → ∃ l, dot (cis (Real.pi + 0) * n) (pts j) <
        dot (cis (Real.pi + 0) * n) (pts l) := by
      intro j hj
      by_contra! hh
      exact hy ⟨j, hj, hh⟩
    exact directed_angular pts n θ hθ.le hπ U i hi hi0 h0 d hd hdθ


/-- Endpoint contacts can be identified with the prescribed witnesses.
The exposed line contains at most two distinct extreme points. -/
theorem directed_angular_canonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set ℂ} (pts : ι → ℂ) (hinj : Function.Injective pts)
    (hext : ∀ j, pts j ∈ K.extremePoints ℝ)
    (n : ℂ) (hn : ‖n‖ = 1) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi)
    (U : ι → Prop) [DecidablePred U] (i : ι) (hi : U i)
    (hi0 : ∀ j, dot (cis (Real.pi + 0) * n) (pts j) ≤ dot (cis (Real.pi + 0) * n) (pts i))
    (d : ι) (hd : ¬ U d)
    (hdθ : ∀ j, dot (cis (Real.pi + θ) * n) (pts j) ≤ dot (cis (Real.pi + θ) * n) (pts d)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c e, U c ∧ ¬ U e ∧
      dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts e) ∧
      (∀ j, dot (cis (Real.pi + σ) * n) (pts j) ≤ dot (cis (Real.pi + σ) * n) (pts c)) ∧
      dot (Complex.I * (cis (Real.pi + σ) * n)) (pts c) <
        dot (Complex.I * (cis (Real.pi + σ) * n)) (pts e) ∧
      (σ = 0 → c = i) ∧ (σ = θ → e = d) := by
  obtain ⟨σ, hσ, c, e, hc, he, heq, hm, ht⟩ :=
    directed_angular_endpoints pts hinj hext n hn θ hθ hπ U i hi hi0 d hd hdθ
  have hn' (s : ℝ) : cis (Real.pi+s) * n ≠ 0 := by
    apply mul_ne_zero
    · intro h
      have hh := norm_cis (Real.pi+s)
      rw [h, norm_zero] at hh
      norm_num at hh
    · intro h
      rw [h, norm_zero] at hn
      norm_num at hn
  have hce : pts c ≠ pts e := fun h => he ((hinj h) ▸ hc)
  refine ⟨σ, hσ, c, e, hc, he, heq, hm, ht, ?_, ?_⟩
  · intro h0
    have heq0 := heq
    have hm0 := hm
    rw [h0] at heq0 hm0
    rcases extreme_face_eq_pair (hn' 0) (hext c) (hext e) (hext i)
        hce heq0.symm ((hm0 i).antisymm (hi0 c)) with h | h
    · exact (hinj h).symm
    · exact (he ((hinj h) ▸ hi)).elim
  · intro hθ'
    have heqθ := heq
    have hmθ := hm
    rw [hθ'] at heqθ hmθ
    rcases extreme_face_eq_pair (hn' θ) (hext c) (hext e) (hext d)
        hce heqθ.symm ((hmθ d).antisymm (hdθ c)) with h | h
    · exact (hd ((hinj h).symm ▸ hc)).elim
    · exact (hinj h).symm

end Bellman.RightPilot.Selection
