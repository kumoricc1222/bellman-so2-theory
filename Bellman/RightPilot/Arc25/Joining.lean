import Bellman.RightPilot.Arc25.RootCheck

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

namespace Cell

def hull (a b : GridInterval) : GridInterval := ⟨min a.lo b.lo, max a.hi b.hi⟩

theorem hull_left {a b : GridInterval} {x : ℝ} (h : a.Contains x) :
    (hull a b).Contains x := by
  rw [GridInterval.contains_iff] at h ⊢
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.lo b.lo)
    GridInterval.grid_positive.le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.hi b.hi)
      GridInterval.grid_positive.le)⟩

theorem hull_right {a b : GridInterval} {x : ℝ} (h : b.Contains x) :
    (hull a b).Contains x := by
  rw [GridInterval.contains_iff] at h ⊢
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast min_le_right a.lo b.lo)
    GridInterval.grid_positive.le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a.hi b.hi)
      GridInterval.grid_positive.le)⟩

/-- Both roots have the same parameter, so only the intersection
of the two parameter ranges can contribute a seam. -/
def commonZ (a b : GridInterval) : GridInterval := ⟨max a.lo b.lo, min a.hi b.hi⟩

theorem commonZ_mem {a b : GridInterval} {z : ℝ} (ha : a.Contains z) (hb : b.Contains z) :
    (commonZ a b).Contains z := by
  rw [GridInterval.contains_iff] at ha hb ⊢
  constructor
  · rcases le_total a.lo b.lo with h | h
    · simpa only [commonZ, max_eq_right h] using hb.1
    · simpa only [commonZ, max_eq_left h] using ha.1
  · rcases le_total a.hi b.hi with h | h
    · simpa only [commonZ, min_eq_left h] using ha.2
    · simpa only [commonZ, min_eq_right h] using hb.2

def joinCheck (c d : Cell) (Q : Preconditioner) : Option Bool := do
  let T ← collect (runXYZ (commonZ c.Z d.Z) (fun i => hull (c.sides i) (d.sides i)))
  return decide (∀ i, RowBounds.qsum (fun j =>
    RowBounds.mag (RowBounds.err Q (fun a b => (T a).slope b) i j)) ≤ 9/10)

/-- If both roots lie in a common box, a single secant bound identifies them. -/
private theorem equal_of_secant (Q : Preconditioner) {F : ℝ → Vec → Vec}
    {z : ℝ} {x y : Vec} (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i, Secant x y (S i) (F z x i) (F z y i))
    (hb : ∀ i, ∑ j, |(1-RowBounds.realQ Q*S) i j| ≤ (9/10 : ℝ))
    (hx : F z x = 0) (hy : F z y = 0) : x = y := by
  have he := newton_secant (RowBounds.realQ Q) S F z x y hs
  have he' (i : Fin 3) : (x-y) i =
      ∑ j, (1-RowBounds.realQ Q*S) i j * (x j-y j) := by
    simpa only [newtonStep, hx, hy, map_zero, sub_zero, Matrix.sub_apply,
      Matrix.one_apply] using he i
  have hn : ‖x-y‖ ≤ (9/10 : ℝ)*‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (9/10 : ℝ)*‖x-y‖)).2
    intro i
    rw [Real.norm_eq_abs, he' i]
    calc
      _ ≤ ∑ j, |(1-RowBounds.realQ Q*S) i j * (x j-y j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(1-RowBounds.realQ Q*S) i j| * ‖x-y‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) j)
          (abs_nonneg _)
      _ = (∑ j, |(1-RowBounds.realQ Q*S) i j|) * ‖x-y‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
  have : ‖x-y‖ = 0 := by linarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

-- Interval magnitude and matrix product enclosure.
private theorem mag_bound {I : GridInterval} {x : ℝ} (hx : I.Contains x) :
    |x| ≤ (RowBounds.mag I : ℝ) := by
  rw [GridInterval.contains_iff] at hx
  unfold RowBounds.mag
  rw [Rat.cast_max, Rat.cast_zero]
  apply le_trans (b := (((max (-I.lo) I.hi : ℤ) / (GridInterval.scale : ℚ) : ℚ) : ℝ))
    _ (le_max_right _ _)
  push_cast
  apply abs_le.mpr
  constructor
  · have hh : -(I.lo : ℝ) ≤ (max (-I.lo) I.hi : ℤ) := by exact_mod_cast le_max_left (-I.lo) I.hi
    have := (div_le_div_iff_of_pos_right GridInterval.grid_positive).2 hh
    rw [neg_div] at this
    push_cast at this
    linarith [hx.1]
  · have hh : (I.hi : ℝ) ≤ (max (-I.lo) I.hi : ℤ) := by exact_mod_cast le_max_right (-I.lo) I.hi
    push_cast at hh
    exact hx.2.trans ((div_le_div_iff_of_pos_right GridInterval.grid_positive).2 hh)

private theorem err_bound (Q : Preconditioner)
    (L : Fin 3 → Fin 3 → GridInterval) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, (L i j).Contains (S i j)) (i j : Fin 3) :
    |(1-RowBounds.realQ Q*S) i j| ≤ (RowBounds.mag (RowBounds.err Q L i j) : ℝ) := by
  have hh := GridInterval.sub_sound (GridInterval.point_sound (if i = j then 1 else 0))
    (show (RowBounds.qrow Q (fun k => L k j) i).Contains
      (∑ k, (Q i k : ℝ) * S k j) from by
        unfold RowBounds.qrow RowBounds.sum3
        simpa only [Fin.sum_univ_three] using
          GridInterval.add_sound
            (GridInterval.add_sound (GridInterval.mul_sound (GridInterval.point_sound _) (hs 0 j))
              (GridInterval.mul_sound (GridInterval.point_sound _) (hs 1 j)))
            (GridInterval.mul_sound (GridInterval.point_sound _) (hs 2 j)))
  apply mag_bound
  by_cases hij : i = j <;>
    simpa only [RowBounds.err, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      RowBounds.realQ, hij, if_true, if_false, Rat.cast_one, Rat.cast_zero] using hh

theorem joinCheck_sound {c d : Cell} {Q : Preconditioner}
    (hc : c.joinCheck d Q = some true) {z : ℝ} {x y : Vec}
    (hz : c.Z.Contains z) (hz' : d.Z.Contains z) (hx : x ∈ c.domain) (hy : y ∈ d.domain)
    (hxd : system z x = 0) (hyd : system z y = 0) : x = y := by
  simp only [joinCheck, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    decide_eq_true_eq] at hc
  obtain ⟨T, ht, hb⟩ := hc
  obtain ⟨S, hs, hS⟩ := runXYZ_sound (collect_spec ht) (commonZ_mem hz hz')
    (fun i => hull_left (domain_iff.mp hx i)) (fun i => hull_right (domain_iff.mp hy i))
  apply equal_of_secant Q S hs _ hxd hyd
  intro i
  have hle := (Rat.cast_le (K := ℝ)).mpr (hb i)
  have hle' : (∑ j, (RowBounds.mag (RowBounds.err Q (fun a b => (T a).slope b) i j) : ℝ))
      ≤ (9/10 : ℝ) := by
    simpa only [RowBounds.qsum, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
      Fin.sum_univ_three] using hle
  exact (Finset.sum_le_sum fun j _ => err_bound Q _ S hS i j).trans hle'

end Cell
end
end Bellman.RightPilot.Arc25
