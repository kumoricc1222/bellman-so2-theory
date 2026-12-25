import Bellman.SO2.FiniteBoundary
import Bellman.SO2.Harmonic

/-! Local angular perturbations of supporting directions of a finite convex
polygon. These distinguish the two anchor vertices sharing a support line. -/

namespace Bellman.SO2

open Filter Set
open scoped Topology

def SupportsOn (S : Set ℂ) (n x : ℂ) : Prop := ∀ y ∈ S, dot n y ≤ dot n x

def StrictSupportOn (S : Set ℂ) (n x : ℂ) : Prop :=
  ∀ y ∈ S, y ≠ x → dot n y < dot n x

theorem dot_cis_turn (t d : ℝ) (x : ℂ) :
    dot (cis (t+d)) x = Real.cos d*dot (cis t) x +
      Real.sin d*dot (Complex.I*cis t) x := by
  simp only [dot, cis_re, cis_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, zero_add, zero_sub,
    Real.cos_add, Real.sin_add]
  ring

/-- A nonzero supporting direction can tie at most two distinct extreme
points, including the case of a segment hull. -/
theorem extreme_face_eq_pair {K : Set ℂ} {n x y w : ℂ}
    (hn : n ≠ 0) (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ)
    (hw : w ∈ K.extremePoints ℝ) (hxy : x ≠ y)
    (hyx : dot n y = dot n x) (hwx : dot n w = dot n x) :
    w = x ∨ w = y := by
  by_contra! h
  have h₁ : dot n (y-x) = 0 := by rw [dot_sub, hyx, sub_self]
  have h₂ : dot n (w-x) = 0 := by rw [dot_sub, hwx, sub_self]
  have hi : ‖n‖^2*sideOfChord x y w =
      dot n (y-x)*dot (Complex.I*n) (w-x) -
      dot n (w-x)*dot (Complex.I*n) (y-x) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sideOfChord, dot, Complex.mul_re, Complex.mul_im]
    ring
  rw [h₁,h₂,zero_mul,zero_mul,sub_self] at hi
  exact third_extreme_off_chord hx hy hw hxy h.1 h.2
    ((mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))

theorem tangential_projection_ne {n x y : ℂ}
    (hn : n ≠ 0) (hxy : x ≠ y) (ha : dot n x = dot n y) :
    dot (Complex.I*n) x ≠ dot (Complex.I*n) y := by
  intro hb
  have h₁ : dot n (x-y) = 0 := by rw [dot_sub, ha, sub_self]
  have h₂ : dot (Complex.I*n) (x-y) = 0 := by rw [dot_sub, hb, sub_self]
  have he : (dot n (x-y))^2 + (dot (Complex.I*n) (x-y))^2 =
      ‖n‖^2 * ‖x-y‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [dot, Complex.mul_re, Complex.mul_im]
    ring
  rw [h₁,h₂,zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he
  exact (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))) he.symm

/-- Tilting a supporting normal by a sufficiently small positive angle
strictly exposes the contact that maximizes the tangential projection on
the original face. The sign parameter also gives clockwise tilts. -/
theorem strict_support_after_tilt {S : Set ℂ} (hS : S.Finite)
    {t s : ℝ} {x : ℂ} (hs : s = 1 ∨ s = -1) (hx : SupportsOn S (cis t) x)
    (htie : ∀ y ∈ S, y ≠ x → dot (cis t) y = dot (cis t) x →
      s*dot (Complex.I*cis t) y < s*dot (Complex.I*cis t) x) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, StrictSupportOn S (cis (t+s*ε)) x := by
  let S' := {y ∈ S | dot (cis t) y < dot (cis t) x}
  have hS' : S'.Finite := hS.subset fun _ h => h.1
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ y ∈ S',
      dot (cis (t+s*ε)) y < dot (cis (t+s*ε)) x := by
    apply hS'.eventually_all.mpr
    intro y hy
    have hcy : Continuous (fun ε : ℝ => dot (cis (t+s*ε)) y) := by
      simp only [dot_comm _ y]
      exact (continuous_dot y).comp (continuous_cis.comp (by fun_prop))
    have hcx : Continuous (fun ε : ℝ => dot (cis (t+s*ε)) x) := by
      simp only [dot_comm _ x]
      exact (continuous_dot x).comp (continuous_cis.comp (by fun_prop))
    exact hcy.continuousAt.eventually_lt hcx.continuousAt (by simpa using hy.2)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, ?_⟩
  intro ε hε y hy hyx
  rcases (hx y hy).lt_or_eq with hylt | heq
  · apply hball (show ε ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact hε.2.trans_le (min_le_left _ _)) y (show y ∈ S' from ⟨hy,hylt⟩)
  · rw [dot_cis_turn, dot_cis_turn, heq]
    have ht := htie y hy hyx heq
    have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (hε.2.trans_le (min_le_right _ _))
    rcases hs with rfl | rfl
    · simp only [one_mul] at ht ⊢
      gcongr
    · simp only [neg_one_mul, Real.sin_neg, Real.cos_neg] at ht ⊢
      have h := mul_lt_mul_of_pos_left ht hsin
      linarith only [h]

/-- The two extreme endpoints of a common support line can be strictly
exposed on the indicated sides of its angle. -/
theorem expose_support_edge_ends {K S : Set ℂ} (hS : S.Finite)
    (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ)
    {t : ℝ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hxmax : SupportsOn S (cis t) x) (hymax : SupportsOn S (cis t) y)
    (hxy : dot (Complex.I*cis t) x < dot (Complex.I*cis t) y) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      StrictSupportOn S (cis (t-ε)) x ∧ StrictSupportOn S (cis (t+ε)) y := by
  have ha : dot (cis t) y = dot (cis t) x :=
    (hxmax y hy).antisymm (hymax x hx)
  have hn : cis t ≠ 0 := by
    intro hn
    have hh := norm_cis t
    simp [hn] at hh
  have hne : x ≠ y := fun h => hxy.ne (congrArg (dot (Complex.I*cis t)) h)
  obtain ⟨δx,hδx,htx⟩ := strict_support_after_tilt hS (s := -1) (Or.inr rfl) hxmax
    (fun w hw hwx hwe => by
      rcases extreme_face_eq_pair hn (he x hx) (he y hy) (he w hw) hne ha hwe with rfl | rfl
      · exact (hwx rfl).elim
      · simpa using hxy)
  obtain ⟨δy,hδy,hty⟩ := strict_support_after_tilt hS (s := 1) (Or.inl rfl) hymax
    (fun w hw hwy hwe => by
      rcases extreme_face_eq_pair hn (he x hx) (he y hy) (he w hw) hne ha (hwe.trans ha) with rfl | rfl
      · simpa using hxy
      · exact (hwy rfl).elim)
  refine ⟨min δx δy, lt_min hδx hδy, fun ε hε => ⟨?_,?_⟩⟩
  · simpa [sub_eq_add_neg] using htx ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  · simpa using hty ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩

/-- An extreme contact of a finite polygon can be made unique by an
arbitrarily small angular change, while keeping that same contact. -/
theorem exists_strict_support_near {K S : Set ℂ} (hS : S.Finite)
    (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ)
    {t ρ : ℝ} (hρ : 0 < ρ) {x : ℂ} (hx : x ∈ S) (hs : SupportsOn S (cis t) x) :
    ∃ a, |a-t| < ρ ∧ StrictSupportOn S (cis a) x := by
  classical
  by_cases h : StrictSupportOn S (cis t) x
  · exact ⟨t, by simpa using hρ, h⟩
  unfold StrictSupportOn at h
  push_neg at h
  obtain ⟨y,hy,hyx,hyge⟩ := h
  have hxy := Ne.symm hyx
  have hty : dot (cis t) y = dot (cis t) x := (hs y hy).antisymm hyge
  have hn : cis t ≠ 0 := by
    intro hn
    have hh := norm_cis t
    simp [hn] at hh
  have htymax : SupportsOn S (cis t) y := fun w hw => (hs w hw).trans_eq hty.symm
  have hh := tangential_projection_ne hn hxy hty.symm
  have hlt : dot (Complex.I*cis t) x < dot (Complex.I*cis t) y ∨
      dot (Complex.I*cis t) y < dot (Complex.I*cis t) x :=
    lt_or_gt_of_ne hh
  rcases hlt with hxy' | hyx'
  · obtain ⟨δ,hδ,hδmem⟩ := expose_support_edge_ends hS he hx hy hs htymax hxy'
    let ε := (min δ ρ)/2
    have hε₀ : 0 < ε := half_pos (lt_min hδ hρ)
    have hεδ : ε < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
    have hερ : ε < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
    refine ⟨t-ε, ?_, (hδmem ε ⟨hε₀,hεδ⟩).1⟩
    rw [show t-ε-t = -ε by ring, abs_neg, abs_of_pos hε₀]
    exact hερ
  · obtain ⟨δ,hδ,hδmem⟩ := expose_support_edge_ends hS he hy hx htymax hs hyx'
    let ε := (min δ ρ)/2
    have hε₀ : 0 < ε := half_pos (lt_min hδ hρ)
    have hεδ : ε < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
    have hερ : ε < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
    refine ⟨t+ε, ?_, (hδmem ε ⟨hε₀,hεδ⟩).2⟩
    rw [add_sub_cancel_left, abs_of_pos hε₀]
    exact hερ

/-- A vertex strictly exposed at both ends of an arc shorter than a
semicircle remains the unique support contact throughout that arc. -/
theorem strict_support_between {S : Set ℂ} {x : ℂ} {α β γ : ℝ}
    (hα : StrictSupportOn S (cis α) x) (hβ : StrictSupportOn S (cis β) x)
    (hγ : γ ∈ Icc α β) (hwidth : β-α < Real.pi) :
    StrictSupportOn S (cis γ) x := by
  intro y hy hyx
  have hl : 0 < dot (cis α) (x-y) := by rw [dot_sub]; exact sub_pos.mpr (hα y hy hyx)
  have hr : 0 < dot (cis β) (x-y) := by rw [dot_sub]; exact sub_pos.mpr (hβ y hy hyx)
  let m := min (dot (cis α) (x-y)) (dot (cis β) (x-y))
  have hm : 0 < m := lt_min hl hr
  have hle : m ≤ dot (cis γ) (x-y) := by
    rw [dot_cis]
    exact harmonic_lower hm.le hγ hwidth
      (by rw [← dot_cis]; exact min_le_left _ _)
      (by rw [← dot_cis]; exact min_le_right _ _)
  rw [dot_sub] at hle
  exact sub_pos.mp (hm.trans_le hle)

/-- A cut through a supporting edge places all strict supporting
directions of each vertex in a single linear interval. -/
theorem strict_support_between_cut {S : Set ℂ} {x : ℂ} {cut α β γ : ℝ}
    (hcut : ¬ StrictSupportOn S (cis cut) x)
    (hα : α ∈ Ioo cut (cut+2*Real.pi)) (hβ : β ∈ Ioo cut (cut+2*Real.pi))
    (hαx : StrictSupportOn S (cis α) x) (hβx : StrictSupportOn S (cis β) x)
    (hγ : γ ∈ Icc α β) : StrictSupportOn S (cis γ) x := by
  apply strict_support_between hαx hβx hγ
  by_contra! h
  rcases h.eq_or_lt with he | hlt
  · unfold StrictSupportOn at hcut
    push_neg at hcut
    obtain ⟨y,hy,hyx,_⟩ := hcut
    have hπ : β = α+Real.pi := by linarith only [he]
    have h₁ := hαx y hy hyx
    have h₂ := hβx y hy hyx
    rw [hπ, cis_add_pi, neg_dot, neg_dot] at h₂
    exact (not_lt_of_ge (neg_le_neg h₁.le)) h₂
  · have hp : StrictSupportOn S (cis (α+2*Real.pi)) x := by
      rwa [cis_periodic α]
    have hcross : StrictSupportOn S (cis (cut+2*Real.pi)) x :=
      strict_support_between hβx hp
        ⟨hβ.2.le,by linarith only [hα.1]⟩ (by linarith only [hlt])
    exact hcut (by rwa [cis_periodic cut] at hcross)

/-- The two contacts of a flat support face rule out a strict support
direction at the cut for any vertex of the polygon. -/
theorem no_strict_support_at_edge_cut {S : Set ℂ} {cut : ℝ} {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hface : dot (cis cut) y = dot (cis cut) x) (hmax : SupportsOn S (cis cut) x)
    {w : ℂ} (hw : w ∈ S) : ¬ StrictSupportOn S (cis cut) w := by
  intro h
  by_cases hwx : w = x
  · subst w
    exact (h y hy hxy.symm).ne hface
  · exact (not_lt_of_ge (hmax w hw)) (h x hx (Ne.symm hwx))

theorem strict_support_angle_order {S : Set ℂ} {x y : ℂ} {cut α α' β β' : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hcutx : ¬ StrictSupportOn S (cis cut) x)
    (hcuty : ¬ StrictSupportOn S (cis cut) y)
    (ha : α ∈ Ioo cut (cut+2*Real.pi)) (ha' : α' ∈ Ioo cut (cut+2*Real.pi))
    (hb : β ∈ Ioo cut (cut+2*Real.pi)) (hb' : β' ∈ Ioo cut (cut+2*Real.pi))
    (hax : StrictSupportOn S (cis α) x) (ha'x : StrictSupportOn S (cis α') x)
    (hby : StrictSupportOn S (cis β) y) (hb'y : StrictSupportOn S (cis β') y)
    (hab : α < β) : α' < β' := by
  by_contra! h
  have ha'b : α' < β := by
    by_contra! hba
    have hh := strict_support_between_cut hcutx ha ha' hax ha'x
      (show β ∈ Icc α α' from ⟨hab.le,hba⟩)
    exact (hh y hy hxy.symm).asymm (hby x hx hxy)
  have hh := strict_support_between_cut hcuty hb' hb hb'y hby
    (show α' ∈ Icc β' β from ⟨h,ha'b.le⟩)
  exact (hh x hx hxy).asymm (ha'x y hy hxy.symm)

end Bellman.SO2
