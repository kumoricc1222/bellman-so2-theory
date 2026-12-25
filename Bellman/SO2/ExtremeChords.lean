import Bellman.SO2.Crossing
import Mathlib.Analysis.Convex.Extreme

/-!
# An edge of a shortest traversal of extreme points separates no remaining edges

If the endpoints A and B of one edge are extreme, and a later edge has
endpoints on opposite sides of its line, the intersection is strictly
inside both edges. Otherwise an extreme endpoint would lie in an open
segment of the convex set. The two-edge uncrossing then shortens the route.
-/

open Set
open scoped Convex

namespace Bellman.SO2

def sideOfChord (a b x : ℂ) : ℝ := dot (Complex.I * (b-a)) (x-a)

@[simp] theorem sideOfChord_left (a b : ℂ) : sideOfChord a b a = 0 := by
  simp [sideOfChord]

@[simp] theorem sideOfChord_right (a b : ℂ) : sideOfChord a b b = 0 := by
  simp only [sideOfChord, dot, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

private theorem sideOfChord_affine (a b c d : ℂ) (t : ℝ) :
    sideOfChord a b (c+t • (d-c)) = (1-t)*sideOfChord a b c+t*sideOfChord a b d := by
  unfold sideOfChord
  rw [show c+t • (d-c)-a = (1-t) • (c-a)+t • (d-a) by
    simp only [smul_sub, sub_smul, one_smul]; abel, dot_add, dot_smul, dot_smul]

private theorem on_line_of_side_zero {a b x : ℂ} (hab : a ≠ b) (h : sideOfChord a b x = 0) :
    ∃ t : ℝ, x = a+t • (b-a) := by
  let u := b-a
  let v := x-a
  have hv : -u.im*v.re+u.re*v.im = 0 := by
    simpa only [sideOfChord, dot, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] using h
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have construct (t : ℝ) (ht : v = t • u) : x = a+t • (b-a) := by
    change x-a = t • (b-a) at ht
    rw [← ht]
    abel
  by_cases hre : u.re = 0
  · have him : u.im ≠ 0 := by
      intro he
      apply hu
      exact Complex.ext (by simpa using hre) (by simpa using he)
    have hvre : v.re = 0 := by
      rw [hre, zero_mul, add_zero, mul_eq_zero, neg_eq_zero] at hv
      exact hv.resolve_left him
    refine ⟨v.im/u.im, construct _ (Complex.ext ?_ ?_)⟩
    · simp [Complex.smul_re, hre, hvre]
    · simp only [Complex.smul_im, smul_eq_mul, div_mul_cancel₀ _ him]
  · refine ⟨v.re/u.re, construct _ (Complex.ext ?_ ?_)⟩
    · simp only [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ hre]
    · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hre]
      linarith only [hv, show u.re*v.im = v.im*u.re by ring, show u.im*v.re = v.re*u.im by ring]

private theorem weak_between_of_side_zero {K : Set ℂ} {a b x : ℂ}
    (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hab : a ≠ b) (hx : x ∈ K) (hxa : x ≠ a) (hxb : x ≠ b)
    (h : sideOfChord a b x = 0) : Wbtw ℝ a x b := by
  obtain ⟨t, ht⟩ := on_line_of_side_zero hab h
  have hc : Collinear ℝ ({a,x,b} : Set ℂ) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b-a, ?_⟩
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨t, by simpa [vadd_eq_add, add_comm] using ht⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  rcases hc.wbtw_or_wbtw_or_wbtw with hax | hxb' | hba
  · exact hax
  · have hstrict : Sbtw ℝ x b a := ⟨hxb', hxb.symm, hab.symm⟩
    have hopen : b ∈ openSegment ℝ x a := by
      rw [openSegment_eq_image_lineMap]
      exact hstrict.mem_image_Ioo
    exact (hxb (hb.2 hx ha.1 hopen).1).elim
  · have hstrict : Sbtw ℝ b a x := ⟨hba, hab, hxa.symm⟩
    have hopen : a ∈ openSegment ℝ b x := by
      rw [openSegment_eq_image_lineMap]
      exact hstrict.mem_image_Ioo
    exact (hab (ha.2 hb.1 hx hopen).1.symm).elim

theorem extreme_chord_crosses_opposite_sides {K : Set ℂ} (hK : Convex ℝ K)
    {a b c d : ℂ} (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hc : c ∈ K) (hd : d ∈ K)
    (hopposite : sideOfChord a b c * sideOfChord a b d < 0) :
    ∃ x, Wbtw ℝ a x b ∧ Wbtw ℝ c x d ∧ ¬ Wbtw ℝ a x c := by
  let l := sideOfChord a b c
  let r := sideOfChord a b d
  let t := l/(l-r)
  let x := c+t • (d-c)
  have hnc : l ≠ 0 := fun hc' => hopposite.ne (by
    change l*r = 0
    rw [hc', zero_mul])
  have hden : l-r ≠ 0 := by
    rcases mul_neg_iff.mp hopposite with ⟨hpos,hneg⟩ | ⟨hneg,hpos⟩
    · exact (sub_pos.2 (hneg.trans hpos)).ne'
    · exact (sub_neg.2 (hneg.trans hpos)).ne
  have hmem : t ∈ Ioo 0 1 := by
    rcases mul_neg_iff.mp hopposite with ⟨hpos,hneg⟩ | ⟨hneg,hpos⟩
    · have hd : 0 < l-r := sub_pos.2 (hneg.trans hpos)
      exact ⟨div_pos hpos hd, (div_lt_one hd).2 (by change r < 0 at hneg; linarith only [hneg])⟩
    · have hd : l-r < 0 := sub_neg.2 (hneg.trans hpos)
      refine ⟨div_pos_of_neg_of_neg hneg hd, (div_lt_iff_of_neg hd).2 ?_⟩
      change 0 < r at hpos
      linarith only [hpos]
  have hzero : sideOfChord a b x = 0 := by
    dsimp only [x]
    rw [sideOfChord_affine]
    change (1-t)*l+t*r = 0
    dsimp [t]
    field_simp [hden]
    ring
  have hopen : x ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image' ℝ]
    exact ⟨t,hmem,rfl⟩
  have hw : Wbtw ℝ c x d := mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ c d hopen)
  have hxK : x ∈ K := hK.segment_subset hc hd hw.mem_segment
  have hca : c ≠ a := by
    intro h
    apply hnc
    change sideOfChord a b c = 0
    rw [h, sideOfChord_left]
  have hcb : c ≠ b := by
    intro h
    apply hnc
    change sideOfChord a b c = 0
    rw [h, sideOfChord_right]
  have hxa : x ≠ a := by
    intro he
    rw [he] at hopen
    exact hca (ha.2 hc hd hopen).1
  have hxb : x ≠ b := by
    intro he
    rw [he] at hopen
    exact hcb (hb.2 hc hd hopen).1
  have hab : a ≠ b := by
    intro he
    apply hnc
    simp [l, he, sideOfChord, dot]
  refine ⟨x, weak_between_of_side_zero ha hb hab hxK hxa hxb hzero, hw, ?_⟩
  intro haxc
  have hseg := haxc.mem_segment
  rw [segment_eq_image' ℝ] at hseg
  obtain ⟨u, _, he⟩ := hseg
  change a+u • (c-a) = x at he
  have hm : sideOfChord a b (a+u • (c-a)) = u*l := by
    rw [sideOfChord_affine, sideOfChord_left, mul_zero, zero_add]
  rw [he, hzero] at hm
  have hu : u = 0 := (mul_eq_zero.1 hm.symm).resolve_right hnc
  exact hxa (by simpa [hu] using he.symm)

/-- Along a shortest open traversal an extreme chord admits no later edge crossing its line. -/
theorem shortest_order_no_later_opposite_edge {K : Set ℂ} (hK : Convex ℝ K)
    (pre mid post : List ℂ) {a b c d : ℂ}
    (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hc : c ∈ K) (hd : d ∈ K)
    (hmin : ∀ ys : List ℂ, ys.Perm (pre ++ (a::b::(mid++(c::d::post)))) →
      chainLength (pre ++ (a::b::(mid++(c::d::post)))) ≤ chainLength ys) :
    0 ≤ sideOfChord a b c * sideOfChord a b d := by
  apply le_of_not_gt
  intro hneg
  obtain ⟨x, hxb, hxd, hxac⟩ := extreme_chord_crosses_opposite_sides hK ha hb hc hd hneg
  exact hxac (shortest_order_no_crossing pre mid post a b c d hmin hxb hxd)

theorem third_extreme_off_chord {K : Set ℂ} {a b x : ℂ}
    (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ) (hx : x ∈ K.extremePoints ℝ)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) : sideOfChord a b x ≠ 0 := by
  intro h
  have h' : Sbtw ℝ a x b := ⟨weak_between_of_side_zero ha hb hab hx.1 hxa hxb h, hxa, hxb⟩
  have hmem : x ∈ openSegment ℝ a b := by
    rw [openSegment_eq_image_lineMap]
    exact h'.mem_image_Ioo
  exact hxa (hx.2 ha.1 hb.1 hmem).1.symm

private theorem same_sign_of_adjacent {α : Type*} (f : α → ℝ) (xs : List α)
    (hnz : ∀ x ∈ xs, f x ≠ 0)
    (h : ∀ pre x y post, xs = pre ++ (x::y::post) → 0 ≤ f x*f y) :
    (∀ x ∈ xs, 0 < f x) ∨ (∀ x ∈ xs, f x < 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hnz a (by simp)
    cases xs with
    | nil =>
      rcases lt_or_gt_of_ne ha with hl | hr
      · exact Or.inr (by intro x hx; simpa using (List.mem_singleton.mp hx) ▸ hl)
      · exact Or.inl (by intro x hx; simpa using (List.mem_singleton.mp hx) ▸ hr)
    | cons b xs =>
      have hprod := h [] a b xs rfl
      have hi := ih (fun x hx => hnz x (List.mem_cons_of_mem a hx))
        (fun pre x y post he => h (a::pre) x y post (by simp only [List.cons_append, ← he]))
      rcases hi with hpos | hneg
      · have hbp := hpos b (by simp)
        have hap : 0 < f a := lt_of_le_of_ne
          (nonneg_of_mul_nonneg_left hprod hbp) ha.symm
        exact Or.inl (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact hap; exact hpos x hx)
      · have hbn := hneg b (by simp)
        have han : f a < 0 := lt_of_le_of_ne
          (nonpos_of_mul_nonneg_left hprod hbn) ha
        exact Or.inr (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact han; exact hneg x hx)

/-- After an edge between distinct extreme points, all remaining distinct extreme vertices
are on one side of its line. This is the geometric condition used by the boundary order. -/
theorem shortest_extreme_remainder_one_side {K : Set ℂ} (hK : Convex ℝ K)
    (pre tail : List ℂ) {a b : ℂ} (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hab : a ≠ b) (ht : ∀ y ∈ tail, y ∈ K.extremePoints ℝ ∧ y ≠ a ∧ y ≠ b)
    (hmin : ∀ ys : List ℂ, ys.Perm (pre ++ (a::b::tail)) →
      chainLength (pre ++ (a::b::tail)) ≤ chainLength ys) :
    (∀ y ∈ tail, 0 < sideOfChord a b y) ∨ (∀ y ∈ tail, sideOfChord a b y < 0) := by
  apply same_sign_of_adjacent (sideOfChord a b)
  · intro x hx
    exact third_extreme_off_chord ha hb (ht x hx).1 hab (ht x hx).2.1 (ht x hx).2.2
  · intro mid c d post he
    rw [he] at ht hmin
    have hc := (ht c (by simp)).1.1
    have hd := (ht d (by simp)).1.1
    exact shortest_order_no_later_opposite_edge hK pre mid post ha hb hc hd hmin

end Bellman.SO2
