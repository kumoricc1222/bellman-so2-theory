import Bellman.RightPilot.Arc25.RootCriterion
import Bellman.SO2.ComplexInterval

open Set Bellman.SO2 GridInterval
open scoped NNReal
namespace Bellman.RightPilot.Arc25
noncomputable section
namespace RowBounds

def sum3 (f : Fin 3 → GridInterval) := ((f 0).add (f 1)).add (f 2)
def qrow (Q : Matrix (Fin 3) (Fin 3) ℚ) (v : Fin 3 → GridInterval) (i : Fin 3) :=
  sum3 fun j => (point (Q i j)).mul (v j)
def err (Q : Matrix (Fin 3) (Fin 3) ℚ)
    (L : Fin 3 → Fin 3 → GridInterval) (i j : Fin 3) :=
  (point (if i = j then 1 else 0)).sub (qrow Q (fun k => L k j) i)
def mag (I : GridInterval) : ℚ := max 0 ((max (-I.lo) I.hi : ℤ) / (scale : ℚ))

def det3 (Q : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1 -
  Q 0 1 * Q 1 0 * Q 2 2 + Q 0 1 * Q 1 2 * Q 2 0 +
  Q 0 2 * Q 1 0 * Q 2 1 - Q 0 2 * Q 1 1 * Q 2 0

def qsum (f : Fin 3 → ℚ) : ℚ := f 0 + f 1 + f 2

def rowsOK (Q : Matrix (Fin 3) (Fin 3) ℚ)
    (L : Fin 3 → Fin 3 → GridInterval) (d v : Fin 3 → GridInterval)
    (r : Fin 3 → ℚ) (h : ℚ) : Bool :=
  decide (det3 Q ≠ 0 ∧ ∀ i, qsum (fun j => mag (err Q L i j)) ≤ 9/10 ∧
    mag (qrow Q v i) + mag (qrow Q d i)*h +
      qsum (fun j => mag (err Q L i j)*r j) ≤ r i)

def realQ (Q : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Q i j

private theorem sum3_sound (I : Fin 3 → GridInterval) (x : Fin 3 → ℝ)
    (hx : ∀ i, (I i).Contains (x i)) : (sum3 I).Contains (∑ i, x i) := by
  simpa only [sum3, Fin.sum_univ_three] using add_sound (add_sound (hx 0) (hx 1)) (hx 2)

private theorem qrow_sound (Q : Matrix (Fin 3) (Fin 3) ℚ)
    (I : Fin 3 → GridInterval) (x : Vec) (hx : ∀ i, (I i).Contains (x i)) (i : Fin 3) :
    (qrow Q I i).Contains ((realQ Q).mulVec x i) := by
  have hh := sum3_sound (fun j => (point (Q i j)).mul (I j))
    (fun j => (Q i j : ℝ) * x j) (fun j => mul_sound (point_sound _) (hx j))
  simpa only [qrow, realQ, Matrix.mulVec, dotProduct] using hh

private theorem mag_sound {I : GridInterval} {x : ℝ} (hx : I.Contains x) :
    |x| ≤ (mag I : ℝ) := by
  rw [contains_iff] at hx
  unfold mag
  rw [Rat.cast_max, Rat.cast_zero]
  apply le_trans (b := (((max (-I.lo) I.hi : ℤ) / (scale : ℚ) : ℚ) : ℝ)) _ (le_max_right _ _)
  push_cast
  apply abs_le.mpr
  constructor
  · have hh : -(I.lo : ℝ) ≤ (max (-I.lo) I.hi : ℤ) := by exact_mod_cast le_max_left (-I.lo) I.hi
    have := (div_le_div_iff_of_pos_right grid_positive).2 hh
    rw [neg_div] at this
    push_cast at this
    linarith [hx.1]
  · have hh : (I.hi : ℝ) ≤ (max (-I.lo) I.hi : ℤ) := by exact_mod_cast le_max_right (-I.lo) I.hi
    push_cast at hh
    exact hx.2.trans ((div_le_div_iff_of_pos_right grid_positive).2 hh)

private theorem err_sound (Q : Matrix (Fin 3) (Fin 3) ℚ)
    (L : Fin 3 → Fin 3 → GridInterval) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, (L i j).Contains (S i j)) (i j : Fin 3) :
    (err Q L i j).Contains ((1-realQ Q*S) i j) := by
  have hh := sub_sound (point_sound (if i = j then 1 else 0))
    (qrow_sound Q (fun k => L k j) (fun k => S k j) (fun k => hs k j) i)
  by_cases hij : i = j <;>
    simpa only [err, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, realQ, hij, if_true, if_false, Rat.cast_one, Rat.cast_zero] using hh

theorem rowsOK_sound (Q : Matrix (Fin 3) (Fin 3) ℚ)
    (L : Fin 3 → Fin 3 → GridInterval) (d v : Fin 3 → GridInterval)
    (r : Fin 3 → ℚ) (h : ℚ) (hc : rowsOK Q L d v r h = true) :
    Q.det ≠ 0 ∧ ∀ i, (∑ j, mag (err Q L i j)) ≤ 9/10 ∧
      mag (qrow Q v i) + mag (qrow Q d i)*h +
      (∑ j, mag (err Q L i j)*r j) ≤ r i := by
  simpa only [rowsOK, decide_eq_true_eq, det3, ← Matrix.det_fin_three,
    qsum, Fin.sum_univ_three] using hc

theorem rows_root (F : ℝ → Vec → Vec) (J : Set ℝ) (z₀ : ℝ) (c : Vec)
    (Q : Matrix (Fin 3) (Fin 3) ℚ) (L : Fin 3 → Fin 3 → GridInterval)
    (d v : Fin 3 → GridInterval) (r : Fin 3 → ℚ) (h : ℚ)
    (hr : ∀ i, 0 ≤ r i) (_hh : 0 ≤ h) (hc : rowsOK Q L d v r h = true)
    (hsec : ∀ z ∈ J, ∀ x ∈ slab c (fun i => (r i : ℝ)),
      ∀ y ∈ slab c (fun i => (r i : ℝ)), ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, Secant x y (S i) (F z x i) (F z y i)) ∧ ∀ i j, (L i j).Contains (S i j))
    (hpar : ∀ z ∈ J, ∃ w : Vec, (∀ i, F z c i - F z₀ c i = w i * (z-z₀)) ∧
      ∀ i, (d i).Contains (w i))
    (hv : ∀ i, (v i).Contains (F z₀ c i)) (hz : ∀ z ∈ J, |z-z₀| ≤ (h : ℝ)) :
    ∀ z ∈ J, ∃! x, x ∈ slab c (fun i => (r i : ℝ)) ∧ F z x = 0 := by
  have hc' := rowsOK_sound Q L d v r h hc
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (mag (err Q L i j) : ℝ)
  let e : Vec := fun i => (mag (qrow Q d i) : ℝ)
  have hmag (I : GridInterval) (x : ℝ) (hx : I.Contains x) : 0 ≤ (mag I : ℝ) :=
    (abs_nonneg x).trans (mag_sound hx)
  have mag_pos (I : GridInterval) : 0 ≤ (mag I : ℝ) := by
    exact_mod_cast (show 0 ≤ mag I from le_max_left _ _)
  have hQ : (realQ Q).det ≠ 0 := by
    change ((Q.map (Rat.castHom ℝ)).det) ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (Rat.cast_ne_zero).mpr hc'.1
  apply root_criterion F (realQ Q) J z₀ c (fun i => (r i : ℝ)) e M
    hQ (fun i => by change 0 ≤ (r i : ℝ); exact_mod_cast (hr i))
    (fun i => mag_pos _) (h : ℝ) hz
    (9/10 : ℝ≥0) (by exact_mod_cast (show (9/10 : ℝ) < 1 by norm_num))
  · intro z hz' x hx y hy
    obtain ⟨S, hs, hb⟩ := hsec z hz' x hx y hy
    refine ⟨S, hs, ?_⟩
    intro i j
    exact mag_sound (err_sound Q L S hb i j)
  · intro z hz'
    obtain ⟨w, hw, hb⟩ := hpar z hz'
    refine ⟨w, hw, ?_⟩
    intro i
    exact mag_sound (qrow_sound Q d w hb i)
  · intro i
    have hv' := mag_sound (qrow_sound Q v (F z₀ c) hv i)
    have hi := (hc'.2 i).2
    have hi' : (mag (qrow Q v i) : ℝ) + (mag (qrow Q d i) : ℝ)*(h : ℝ) +
        (∑ j, (mag (err Q L i j) : ℝ)*(r j : ℝ)) ≤ (r i : ℝ) := by
      exact_mod_cast hi
    exact (add_le_add_right (add_le_add_right hv' _) _).trans hi'
  · intro i
    have hi := (hc'.2 i).1
    have hi' : (∑ j, (mag (err Q L i j) : ℝ)) ≤ (9/10 : ℝ) := by
      have hh' : (((∑ j, mag (err Q L i j)) : ℚ) : ℝ) ≤ ((9/10 : ℚ) : ℝ) := by
        exact_mod_cast hi
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using hh'
    exact hi'
-- A non-diagonal preconditioner with its exact inverse.
private example :
    rowsOK (!![1,1,0; 0,1,1; 0,0,1] : Matrix (Fin 3) (Fin 3) ℚ)
      (fun i j => point ((!![1,-1,1; 0,1,-1; 0,0,1] : Matrix (Fin 3) (Fin 3) ℚ) i j))
      (fun _ => point 0) (fun _ => point 0) (fun _ => 1) 1 = true := by
  decide +kernel

end RowBounds
end
end Bellman.RightPilot.Arc25
