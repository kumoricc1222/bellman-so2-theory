import Bellman.RightPilot.Arc25.Joining

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section
namespace RootSlope

def radVec : Fin 3 → ℚ := ![1,2,17/5]

/-- Weighted sup-norm estimate for an affine secant identity. -/
theorem weighted_bound (R : Vec) (hR : ∀ i, 0 < R i) (x y : Vec)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (g : Vec) (δ : ℝ)
    (he : ∀ i, x i-y i = (∑ j, E i j*(x j-y j)) - g i*δ)
    (hb : ∀ i, |g i| + (∑ j, |E i j| * R j) < R i) :
    ∀ i, |x i-y i| ≤ R i * |δ| := by
  classical
  let v : Fin 3 → ℝ := fun i => |x i-y i| / R i
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hm (i : Fin 3) : v i ≤ v a := hmax i (Finset.mem_univ _)
  have hv : 0 ≤ v a := div_nonneg (abs_nonneg _) (hR a).le
  have hvb (i : Fin 3) : |x i-y i| ≤ R i * v a := by
    have := (div_le_iff₀ (hR i)).mp (hm i)
    simpa only [v, mul_comm] using this
  have hle : v a ≤ |δ| := by
    by_contra! hn
    have hvp : 0 < v a := (abs_nonneg δ).trans_lt hn
    have h1 : |x a-y a| ≤
        ((∑ j, |E a j| * R j) + |g a|) * v a := by
      rw [he]
      calc
        _ ≤ |∑ j, E a j * (x j-y j)| + |g a*δ| := abs_sub _ _
        _ ≤ (∑ j, |E a j| * (R j*v a)) + |g a| * v a := by
          apply add_le_add
          · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hvb j) (abs_nonneg _))
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hn.le (abs_nonneg _)
        _ = _ := by rw [add_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl
                    intro j hj; ring
    have h2 := mul_lt_mul_of_pos_right (hb a) hvp
    have hvEq : |x a-y a| = R a * v a := by
      dsimp [v]
      field_simp [ne_of_gt (hR a)]
    linarith
  intro i
  exact (hvb i).trans (mul_le_mul_of_nonneg_left hle (hR i).le)

def slopeCheck (c : Cell) (Q : Cell.Preconditioner) : Option Bool := do
  let T ← Cell.collect (runXYZ c.Z c.sides)
  let U ← Cell.collect (runZ c.Z c.sides)
  return decide (∀ i, RowBounds.mag (RowBounds.qrow Q (fun j => (U j).slope 0) i) +
    RowBounds.qsum (fun j => RowBounds.mag (RowBounds.err Q (fun a b => (T a).slope b) i j) *
      radVec j) < radVec i)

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

private theorem err_bound (Q : Cell.Preconditioner)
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



private theorem param_sound {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 1)} (ht : ∀ i, runZ Z B i = some (T i))
    {z w : ℝ} (hz : Z.Contains z) (hw : Z.Contains w)
    {y : Vec} (hy : ∀ j, (B j).Contains (y j)) :
    ∃ d : Vec, (∀ i, system z y i - system w y i = d i * (z-w)) ∧
      ∀ i, ((T i).slope 0).Contains (d i) := by
  have hh (i : Fin 3) := Formula.sound (f := residual i)
    (w := ![SlopeBox.var 0 Z, SlopeBox.const (B 0), SlopeBox.const (B 1), SlopeBox.const (B 2)])
    (x := ![z]) (y := ![w])
    (show ∀ j : Fin 4, ((![SlopeBox.var 0 Z, SlopeBox.const (B 0),
      SlopeBox.const (B 1), SlopeBox.const (B 2)] : Fin 4 → SlopeBox (Fin 1)) j).Encloses
        ![z] ![w] (![z,y 0,y 1,y 2] j) (![w,y 0,y 1,y 2] j) from by
      intro j
      fin_cases j
      · exact SlopeBox.var_sound 0 Z hz hw
      · exact SlopeBox.const_sound _ (hy 0)
      · exact SlopeBox.const_sound _ (hy 1)
      · exact SlopeBox.const_sound _ (hy 2)) (ht i)
  have hd (i : Fin 3) := (hh i).2.2
  choose d he hb using hd
  refine ⟨fun i => d i 0, ?_, fun i => hb i 0⟩
  intro i
  simpa only [Secant, Fin.sum_univ_one, Matrix.cons_val_zero, residual_eval, system] using he i

private theorem qrow_bound (Q : Cell.Preconditioner) (I : Fin 3 → GridInterval)
    (d : Vec) (hd : ∀ i, (I i).Contains (d i)) (i : Fin 3) :
    |(RowBounds.realQ Q).mulVec d i| ≤ (RowBounds.mag (RowBounds.qrow Q I i) : ℝ) := by
  apply mag_bound
  unfold RowBounds.qrow RowBounds.sum3
  simpa only [RowBounds.realQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    GridInterval.add_sound
      (GridInterval.add_sound (GridInterval.mul_sound (GridInterval.point_sound (Q i 0)) (hd 0))
        (GridInterval.mul_sound (GridInterval.point_sound (Q i 1)) (hd 1)))
      (GridInterval.mul_sound (GridInterval.point_sound (Q i 2)) (hd 2))

private theorem root_identity (Q S : Matrix (Fin 3) (Fin 3) ℝ)
    (x y d : Vec) (δ : ℝ)
    (h : S.mulVec (x-y) = -(δ • d)) :
    ∀ i, x i-y i = (∑ j, (1-Q*S) i j * (x j-y j)) - Q.mulVec d i * δ := by
  have he : (1-Q*S).mulVec (x-y) = (x-y) + δ • Q.mulVec d := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_neg, Matrix.mulVec_smul]
    abel
  intro i
  have hi := congrFun he i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi
  change x i - y i = (∑ j, (1-Q*S) i j * (x j-y j)) -
    (∑ j, Q i j * d j) * δ
  linarith

set_option maxHeartbeats 1500000 in
theorem same_cell {c : Cell} {Q : Cell.Preconditioner}
    (hc : slopeCheck c Q = some true) {z w : ℝ} {x y : Vec}
    (hz : c.Z.Contains z) (hw : c.Z.Contains w)
    (hx : x ∈ c.domain) (hy : y ∈ c.domain)
    (hroot : system z x = 0) (hroot' : system w y = 0) :
    ∀ i, |x i-y i| ≤ (radVec i : ℝ) * |z-w| := by
  simp only [slopeCheck, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    decide_eq_true_eq] at hc
  obtain ⟨T,hT,U,hU,hb⟩ := hc
  obtain ⟨S,hs,hS⟩ := runXYZ_sound (Cell.collect_spec hT) hz
    (Cell.domain_iff.mp hx) (Cell.domain_iff.mp hy)
  obtain ⟨d,hd,hD⟩ := param_sound (Cell.collect_spec hU) hz hw (Cell.domain_iff.mp hy)
  have heq : S.mulVec (x-y) = -((z-w) • d) := by
    funext i
    have hi := hs i
    have hi' := hd i
    rw [hroot, hroot'] at *
    simp only [Pi.zero_apply] at hi hi'
    change (∑ j, S i j * (x j-y j)) = -( (z-w) * d i)
    unfold Secant at hi
    linarith
  have hr (i : Fin 3) : 0 < (radVec i : ℝ) := by
    fin_cases i <;> norm_num [radVec]
  apply weighted_bound (fun i => (radVec i : ℝ)) hr x y (1-RowBounds.realQ Q*S)
    ((RowBounds.realQ Q).mulVec d) (z-w)
  · exact root_identity _ _ _ _ _ _ heq
  · intro i
    have hi := (Rat.cast_lt (K := ℝ)).mpr (hb i)
    have hi' : (RowBounds.mag (RowBounds.qrow Q (fun j => (U j).slope 0) i) : ℝ) +
        (∑ j, (RowBounds.mag (RowBounds.err Q (fun a b => (T a).slope b) i j) : ℝ) *
          (radVec j : ℝ)) < (radVec i : ℝ) := by
      simpa only [RowBounds.qsum, Fin.sum_univ_three, Rat.cast_add, Rat.cast_mul] using hi
    exact (add_le_add (qrow_bound Q _ d hD i)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (err_bound Q _ S hS i j) (hr j).le)).trans_lt hi'

end RootSlope
end
end Bellman.RightPilot.Arc25
