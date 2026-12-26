import Bellman.SO2.SupportOrientation

/-! In the plane, sorted generators in an upper half-plane have extremal
projections along the two boundary scans. Hence checking those sums
bounds every independent fractional choice of generators. -/

namespace Bellman.SO2

open List Set

def UpperGenerator (g : ℂ) : Prop :=
  0 ≤ g.im ∧ (g.im = 0 → 0 ≤ g.re)

private theorem projection_prefix_sign {u a b : ℂ} (hu : 0 ≤ u.re)
    (ha : UpperGenerator a) (hb : UpperGenerator b) (hor : 0 ≤ cross a b)
    (hp : 0 < dot u b) : 0 ≤ dot u a := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨hb₀,hb₁⟩ := hb
  rcases ha₀.eq_or_lt with haeq | hapos
  · have h := ha₁ haeq.symm
    simpa [dot,haeq.symm] using mul_nonneg hu h
  rcases hb₀.eq_or_lt with hbeq | hbpos
  · have h : 0 < u.re*b.re := by simpa [dot,hbeq.symm] using hp
    have hpos := pos_of_mul_pos_right h hu
    have he : cross a b = -(a.im*b.re) := by simp [cross,hbeq.symm]
    rw [he] at hor
    exact ((not_lt_of_ge hor) (neg_lt_zero.mpr (mul_pos hapos hpos))).elim
  · have h : dot u a * b.im - dot u b * a.im = u.re*cross a b := by
      unfold dot cross
      ring
    have hm := mul_nonneg hu hor
    have hpos := mul_pos hp hapos
    have hh : 0 ≤ dot u a*b.im := by linarith only [h,hm,hpos]
    exact nonneg_of_mul_nonneg_left hh hbpos

private theorem list_dot_map_sum (u : ℂ) (xs : List ℂ) :
    dot u xs.sum = (xs.map (dot u)).sum := by
  induction xs with
  | nil => simp
  | cons x ys ih => simp [ih]

private theorem sum_nonpos_of_mem (xs : List ℝ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    simpa only [List.sum_cons] using
      add_nonpos (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem exists_projection_prefix (u : ℂ) (gs : List (ℂ×ℝ))
    (hw : ∀ g ∈ gs, g.2 ∈ Icc (0 : ℝ) 1)
    (hs : gs.Pairwise (fun a b => 0 < dot u b.1 → 0 ≤ dot u a.1)) :
    ∃ k : ℕ, dot u (gs.map (fun g => g.2 • g.1)).sum ≤
      dot u ((gs.take k).map Prod.fst).sum := by
  induction gs with
  | nil => exact ⟨0,le_rfl⟩
  | cons g gs ih =>
    have hgs : ∀ a ∈ gs, a.2 ∈ Icc (0 : ℝ) 1 := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    by_cases hn : 0 ≤ dot u g.1
    · obtain ⟨k,hk⟩ := ih hgs hs.of_cons
      refine ⟨k+1,?_⟩
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,dot_add,dot_smul]
      exact add_le_add (mul_le_of_le_one_left hn (hw g List.mem_cons_self).2) hk
    · refine ⟨0,?_⟩
      rw [list_dot_map_sum]
      simp only [List.map_map,Function.comp_def,List.take_zero,List.map_nil,List.sum_nil,dot_zero]
      apply sum_nonpos_of_mem
      intro s hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      have ha' : dot u a.1 ≤ 0 := by
        rcases List.mem_cons.mp ha with rfl | hat
        · exact le_of_lt (not_le.mp hn)
        · exact le_of_not_gt (fun h => hn (List.rel_of_pairwise_cons hs hat h))
      rw [dot_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (hw a ha).1 ha'

/-- A planar zonotope is contained in the disk if the forward and backward
scans along its sorted generators are in the disk. -/
theorem norm_le_of_zonotope_scans (base : ℂ) (gs : List (ℂ×ℝ)) {R : ℝ}
    (hw : ∀ g ∈ gs, g.2 ∈ Icc (0 : ℝ) 1)
    (hu : ∀ g ∈ gs, UpperGenerator g.1)
    (hor : gs.Pairwise (fun a b => 0 ≤ cross a.1 b.1))
    (hF : ∀ k : ℕ, ‖base+((gs.take k).map Prod.fst).sum‖ ≤ R)
    (hB : ∀ k : ℕ, ‖base+((gs.reverse.take k).map Prod.fst).sum‖ ≤ R) :
    ‖base+(gs.map (fun g => g.2 • g.1)).sum‖ ≤ R := by
  let u := base+(gs.map (fun g => g.2 • g.1)).sum
  change ‖u‖ ≤ R
  have hR : 0 ≤ R := (norm_nonneg _).trans (hF 0)
  by_cases huz : u = 0
  · simpa [huz]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr huz
  have hbound {v : ℂ} (hv : ‖v‖ ≤ R) (he : dot u u ≤ dot u v) : ‖u‖ ≤ R := by
    apply le_of_mul_le_mul_left _ hupos
    rw [← sq,← dot_self]
    exact he.trans ((dot_le _ _).trans (mul_le_mul_of_nonneg_left hv hupos.le))
  rcases le_or_gt 0 u.re with h | h
  · have hs : gs.Pairwise (fun a b => 0 < dot u b.1 → 0 ≤ dot u a.1) := by
      apply List.Pairwise.imp_of_mem _ hor
      intro a b ha hb ho hp
      exact projection_prefix_sign h (hu a ha) (hu b hb) ho hp
    obtain ⟨k,hk⟩ := exists_projection_prefix u gs hw hs
    apply hbound (hF k)
    dsimp only [u] at hk ⊢
    simp only [dot_add]
    exact add_le_add_left hk _
  · have hs : gs.reverse.Pairwise (fun a b => 0 < dot u b.1 → 0 ≤ dot u a.1) := by
      rw [List.pairwise_reverse]
      apply List.Pairwise.imp_of_mem _ hor
      intro a b ha hb ho hp
      by_contra! hn
      have h₀ : 0 ≤ (-u).re := by simpa using (neg_nonneg.mpr h.le)
      have h₁ : 0 < dot (-u) b.1 := by rw [neg_dot]; exact neg_pos.mpr hn
      have h₂ := projection_prefix_sign h₀ (hu a ha) (hu b hb) ho h₁
      rw [neg_dot] at h₂
      linarith only [hp,h₂]
    obtain ⟨k,hk⟩ := exists_projection_prefix u gs.reverse (by simpa using hw) hs
    rw [List.map_reverse,List.sum_reverse] at hk
    apply hbound (hB k)
    change dot u (base+(gs.map (fun g => g.2 • g.1)).sum) ≤ _
    rw [dot_add,dot_add]
    exact add_le_add_left hk _

end Bellman.SO2
