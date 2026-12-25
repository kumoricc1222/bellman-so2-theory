import Bellman.Triangle.AdjacentFace

open Set Bellman.SO2 Bellman.General
open scoped Classical
namespace Bellman.Geometry

/-- A chosen representative in the half-open turn starting at the left normal. -/
theorem lift_normal (l : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t ∈ Ico l (l + 2*Real.pi), cis t = u := by
  have hp := mul_pos two_pos Real.pi_pos
  let t := toIcoMod hp l u.arg
  refine ⟨t,toIcoMod_mem_Ico hp l u.arg,?_⟩
  have h : cis u.arg = u := by simpa [cis,hu] using Complex.norm_mul_exp_arg_mul_I u
  calc
    cis t = cis (t + toIcoDiv hp l u.arg • (2*Real.pi)) :=
      (cis_periodic.zsmul (toIcoDiv hp l u.arg) t).symm
    _ = u := by rw [show t + toIcoDiv hp l u.arg • (2*Real.pi) = u.arg from
      toIcoMod_add_toIcoDiv_zsmul hp l u.arg,h]

private theorem positive_normal {n : ℂ} (h : n ≠ 0) :
    ∃ a : ℝ, 0 < ‖n‖ ∧ n = ‖n‖ • cis a := by
  refine ⟨n.arg,norm_pos_iff.mpr h,?_⟩
  simpa only [cis,Complex.real_smul] using (Complex.norm_mul_exp_arg_mul_I n).symm

private theorem scaled_cross (a b : ℝ) (x y : ℂ) :
    cross (a • x) (b • y) = a*b*cross x y := by
  simp [cross]; ring

private theorem endpoint_hull {S : Set ℂ} {n v : ℂ} (h : SupportsOn S n v) :
    SupportsOn (convexHull ℝ S) n v := by
  apply show convexHull ℝ S ⊆ {y | dot n y ≤ dot n v} from convexHull_min h ?_
  intro x hx y hy a b ha hb hab
  change dot n x ≤ dot n v at hx
  change dot n y ≤ dot n v at hy
  change dot n (a • x + b • y) ≤ dot n v
  rw [dot_add,dot_smul,dot_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])

private theorem edge_left {a v b : ℂ} {rest : List ℂ}
    (h : OrientedBoundary (a :: v :: b :: rest)) :
    SupportsOn {x | x ∈ a :: v :: b :: rest} (Complex.I * (a-v)) v := by
  intro x hx
  have hs : 0 ≤ sideOfChord a v x := by
    rcases List.mem_cons.mp hx with e|hx
    · simp [e]
    rcases List.mem_cons.mp hx with e|hx
    · simp [e]
    exact (h (((List.singleton_sublist.mpr hx).cons₂ v).cons₂ a)).le
  have eq : dot (Complex.I * (a-v)) v - dot (Complex.I * (a-v)) x = sideOfChord a v x := by
    simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
  exact sub_nonneg.mp (eq.symm ▸ hs)

private theorem edge_right {a v b : ℂ} {rest : List ℂ}
    (h : OrientedBoundary (a :: v :: b :: rest)) :
    SupportsOn {x | x ∈ a :: v :: b :: rest} (-(Complex.I * (b-v))) v := by
  intro x hx
  have hs : 0 ≤ sideOfChord v b x := by
    rcases List.mem_cons.mp hx with e|hx
    · rw [e,show sideOfChord v b a = sideOfChord a v b by
        simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring]
      exact (h (((List.nil_sublist rest).cons₂ b).cons₂ v |>.cons₂ a)).le
    rcases List.mem_cons.mp hx with e|hx
    · simp [e]
    rcases List.mem_cons.mp hx with e|hx
    · simp [e]
    exact (h ((((List.singleton_sublist.mpr hx).cons₂ b).cons₂ v).cons a)).le
  rw [sideOfChord,dot_sub] at hs
  rw [neg_dot,neg_dot]
  linarith

private theorem short_window {l r : ℝ} (hr : r ∈ Ico l (l+2*Real.pi))
    (h : 0 < Real.sin (r-l)) : l < r ∧ r-l < Real.pi := by
  constructor
  · exact lt_of_le_of_ne hr.1 (fun e => by simp [e] at h)
  by_contra! bad
  rw [← Real.sin_sub_two_pi] at h
  exact not_le_of_gt h (Real.sin_nonpos_of_nonnpos_of_neg_pi_le (by linarith [hr.2]) (by linarith))

private theorem window_of_sines {l r t : ℝ} (h₀ : l < r)
    (ht : t ∈ Ico l (l+2*Real.pi))
    (h₁ : 0 ≤ Real.sin (t-l)) (h₂ : 0 ≤ Real.sin (r-t)) : t ∈ Icc l r := by
  refine ⟨ht.1,?_⟩
  have a : t-l ≤ Real.pi := by
    by_contra! bad
    rw [← Real.sin_sub_two_pi] at h₁
    exact not_lt_of_ge h₁ (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith))
  by_contra! bad
  exact not_lt_of_ge h₂ (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- The list starts at the predecessor. No assumption about a supporting
direction, face, or aperture is needed. The entire hull is tested. -/
theorem adjacent_normal_cone {a v b : ℂ} {rest : List ℂ}
    (ho : OrientedBoundary (a :: v :: b :: rest)) :
    let K := convexHull ℝ {x | x ∈ a :: v :: b :: rest}
    ∃ l r : ℝ, l < r ∧ r-l < Real.pi ∧
      Complex.I * (a-v) = ‖Complex.I * (a-v)‖ • cis l ∧
      -(Complex.I * (b-v)) = ‖-(Complex.I * (b-v))‖ • cis r ∧
      SupportsOn K (cis l) a ∧ SupportsOn K (cis l) v ∧
      SupportsOn K (cis r) v ∧ SupportsOn K (cis r) b ∧
      (∀ u : ℂ, ‖u‖ = 1 →
        (SupportsOn K u v ↔ dot u (a-v) ≤ 0 ∧ dot u (b-v) ≤ 0) ∧
        (SupportsOn K u v ↔ ∃ t ∈ Icc l r, cis t = u)) ∧
      ∀ t ∈ Ioo l r, StrictSupportOn K (cis t) v := by
  let S := {x | x ∈ a :: v :: b :: rest}
  let K := convexHull ℝ S
  let L := Complex.I * (a-v)
  let R := -(Complex.I * (b-v))
  have det : 0 < cross L R := by
    rw [show cross L R = sideOfChord a v b by
      simp [L,R,cross,sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring]
    exact ho ((((List.nil_sublist rest).cons₂ b).cons₂ v).cons₂ a)
  have nzL : L ≠ 0 := by intro e; simp [e,cross] at det
  have nzR : R ≠ 0 := by intro e; simp [e,cross] at det
  obtain ⟨l,pl,hl⟩ := positive_normal nzL
  obtain ⟨s,pr,hs⟩ := positive_normal nzR
  obtain ⟨r,hr',eq⟩ := lift_normal l (norm_cis s)
  have hr : R = ‖R‖ • cis r := by rw [eq]; exact hs
  have hsin : 0 < Real.sin (r-l) := by
    have hh : 0 < cross (‖L‖ • cis l) (‖R‖ • cis r) := by rw [← hl,← hr]; exact det
    rw [scaled_cross,cross_cis] at hh
    exact pos_of_mul_pos_right hh (mul_pos pl pr).le
  obtain ⟨lr,hw⟩ := short_window hr' hsin
  have scale {n : ℂ} {t : ℝ} (hn : 0 < ‖n‖) (e : n = ‖n‖ • cis t)
      (h : SupportsOn S n v) : SupportsOn K (cis t) v := by
    apply endpoint_hull
    intro x hx
    have hh := h x hx
    rw [e,smul_dot,smul_dot] at hh
    exact le_of_mul_le_mul_left hh hn
  have left := scale pl hl (edge_left ho)
  have right := scale pr hr (edge_right ho)
  have ltie : dot (cis l) a = dot (cis l) v := by
    apply mul_left_cancel₀ pl.ne'
    rw [← smul_dot,← smul_dot,← hl]
    simp [L,dot,Complex.mul_re,Complex.mul_im]; ring
  have rtie : dot (cis r) b = dot (cis r) v := by
    apply mul_left_cancel₀ pr.ne'
    rw [← smul_dot,← smul_dot,← hr]
    simp [R,dot,Complex.mul_re,Complex.mul_im]; ring
  refine ⟨l,r,lr,hw,hl,hr,fun x hx => (left x hx).trans_eq ltie.symm,left,right,
    fun x hx => (right x hx).trans_eq rtie.symm,?_,?_⟩
  · intro u hu
    have forward (h : SupportsOn K u v) : dot u (a-v) ≤ 0 ∧ dot u (b-v) ≤ 0 := by
      rw [dot_sub,dot_sub]
      exact ⟨sub_nonpos.mpr (h _ (subset_convexHull ℝ S (by simp [S]))),
        sub_nonpos.mpr (h _ (subset_convexHull ℝ S (by simp [S])))⟩
    have middle (h : dot u (a-v) ≤ 0 ∧ dot u (b-v) ≤ 0) :
        ∃ t ∈ Icc l r, cis t = u := by
      obtain ⟨t,ht,rfl⟩ := lift_normal l hu
      refine ⟨t,window_of_sines lr ht ?_ ?_,rfl⟩
      · apply nonneg_of_mul_nonneg_right _ pl
        rw [← cross_cis,show ‖L‖ * cross (cis l) (cis t) = cross (‖L‖ • cis l) (cis t) by
          simp [cross]; ring,← hl]
        rw [show cross L (cis t) = -dot (cis t) (a-v) by
          simp [L,cross,dot,Complex.mul_re,Complex.mul_im]; ring]
        exact neg_nonneg.mpr h.1
      · apply nonneg_of_mul_nonneg_right _ pr
        rw [← cross_cis,show ‖R‖ * cross (cis t) (cis r) = cross (cis t) (‖R‖ • cis r) by
          simp [cross]; ring,← hr]
        rw [show cross (cis t) R = -dot (cis t) (b-v) by
          simp [R,cross,dot,Complex.mul_re,Complex.mul_im]; ring]
        exact neg_nonneg.mpr h.2
    have backward (h : ∃ t ∈ Icc l r, cis t = u) : SupportsOn K u v := by
      obtain ⟨t,ht,rfl⟩ := h
      exact same_vertex_slot left right ht hw
    exact ⟨⟨forward,backward ∘ middle⟩,⟨middle ∘ forward,backward⟩⟩
  · intro t ht
    refine open_cone left right ?_ ht hw
    intro y _ h₁ h₂
    have ne : cross (cis l) (cis r) ≠ 0 := by rw [cross_cis]; exact hsin.ne'
    apply Complex.ext
    · apply mul_left_cancel₀ ne
      unfold dot at h₁ h₂
      unfold cross
      linear_combination (cis r).im * h₁ - (cis l).im * h₂
    · apply mul_left_cancel₀ ne
      unfold dot at h₁ h₂
      unfold cross
      linear_combination (cis l).re * h₂ - (cis r).re * h₁

end Bellman.Geometry
