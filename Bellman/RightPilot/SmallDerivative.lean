import Bellman.RightPilot.LargeInterval
import Bellman.RightPilot.ColumnIdentity
import Bellman.RightPilot.Adaptive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Bellman.SO2 Bellman.SO2.S26
noncomputable section
namespace Bellman.RightPilot.SmallDerivative
open Large

/-- Differentiate the trigonometric coordinates while keeping z,a,b fixed. -/
def ds : Expr → Expr
  | .var i => if i = 3 then .neg (.var 4) else if i = 4 then .var 3 else .num 0
  | .num _ => .num 0
  | .add u v => .add (ds u) (ds v)
  | .neg u => .neg (ds u)
  | .mul u v => .add (.mul (ds u) v) (.mul u (ds v))

private theorem var_deriv (z σ : ℝ) (i : Fin 5) :
    HasDerivAt (fun t => vars z t i) ((ds (.var i)).eval (vars z σ)) σ := by
  fin_cases i <;> simp [ds, Expr.eval, vars]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact Real.hasDerivAt_cos _
  · exact Real.hasDerivAt_sin _

theorem ds_correct (e : Expr) (z σ : ℝ) :
    HasDerivAt (fun t => e.eval (vars z t)) ((ds e).eval (vars z σ)) σ := by
  induction e with
  | var i => exact var_deriv z σ i
  | num q => simpa [Expr.eval, ds] using (hasDerivAt_const σ (q : ℝ))
  | add u v hu hv => exact hu.add hv
  | neg u hu => exact hu.neg
  | mul u v hu hv => exact hu.mul hv



open Bellman.SO2.RationalInterval

private def sum5 (f : Fin 5 → RationalInterval) : RationalInterval :=
  (f 0).add ((f 1).add ((f 2).add ((f 3).add (f 4))))

private theorem sum5_sound (B : Fin 5 → RationalInterval) (v : Fin 5 → ℝ)
    (h : ∀ i, (B i).Contains (v i)) : (sum5 B).Contains (∑ i, v i) := by
  have hh := add_contains (h 0) (add_contains (h 1)
    (add_contains (h 2) (add_contains (h 3) (h 4))))
  simpa [sum5, Fin.sum_univ_succ] using hh

private def part (m : ℕ) (i : Fin 5) (im : Bool) : Expr :=
  if im then (exprs m i).2 else (exprs m i).1

private def vb (B W : Fin 5 → RationalInterval) (m : ℕ) (im : Bool) : RationalInterval :=
  sum5 fun i => (W i).mul ((part m i im).bound B)

private def db (B W D : Fin 5 → RationalInterval) (m : ℕ) (im : Bool) : RationalInterval :=
  sum5 fun i => ((D i).mul ((part m i im).bound B)).add
    ((W i).mul ((ds (part m i im)).bound B))

def normDerivBound (B W D : Fin 5 → RationalInterval) (m : ℕ) : RationalInterval :=
  (point 2).mul (((vb B W m false).mul (db B W D m false)).add
    ((vb B W m true).mul (db B W D m true)))

private theorem vb_sound (B W : Fin 5 → RationalInterval) (v w : Fin 5 → ℝ)
    (h : ∀ i, (B i).Contains (v i)) (hw : ∀ i, (W i).Contains (w i))
    (m : ℕ) (im : Bool) :
    (vb B W m im).Contains (∑ i, w i * (part m i im).eval v) := by
  exact sum5_sound _ _ fun i => mul_contains (hw i) (Expr.sound B v h _)

private theorem db_sound (B W D : Fin 5 → RationalInterval) (v w d : Fin 5 → ℝ)
    (h : ∀ i, (B i).Contains (v i)) (hw : ∀ i, (W i).Contains (w i))
    (hd : ∀ i, (D i).Contains (d i)) (m : ℕ) (im : Bool) :
    (db B W D m im).Contains
      (∑ i, (d i * (part m i im).eval v + w i * (ds (part m i im)).eval v)) := by
  exact sum5_sound _ _ fun i => add_contains
    (mul_contains (hd i) (Expr.sound B v h _))
    (mul_contains (hw i) (Expr.sound B v h _))

private def coord (z : ℝ) (w : ℝ → Fin 5 → ℝ) (m : ℕ) (im : Bool) (t : ℝ) : ℝ :=
  ∑ i, w t i * (part m i im).eval (vars z t)

private theorem coord_deriv (z σ : ℝ) (w : ℝ → Fin 5 → ℝ) (d : Fin 5 → ℝ)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (d i) σ) (m : ℕ) (im : Bool) :
    HasDerivAt (coord z w m im)
      (∑ i, (d i * (part m i im).eval (vars z σ) +
        w σ i * (ds (part m i im)).eval (vars z σ))) σ := by
  change HasDerivAt (fun t => ∑ i, w t i * (part m i im).eval (vars z t)) _ σ
  convert HasDerivAt.sum (u := Finset.univ) (fun i _ => (hw i).mul (ds_correct (part m i im) z σ)) using 1


/-- Soundness of the rational enclosure for the derivative of squared norm. -/
theorem norm_deriv_sound (z σ : ℝ) (w : ℝ → Fin 5 → ℝ) (d : Fin 5 → ℝ)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (d i) σ)
    (B W D : Fin 5 → RationalInterval)
    (h : ∀ i, (B i).Contains (vars z σ i))
    (hw' : ∀ i, (W i).Contains (w σ i)) (hd : ∀ i, (D i).Contains (d i))
    (m : ℕ) :
    ∃ q, HasDerivAt (fun t => (coord z w m false t)^2 + (coord z w m true t)^2) q σ ∧
      (normDerivBound B W D m).Contains q := by
  let f := fun im => ∑ i, w σ i * (part m i im).eval (vars z σ)
  let g := fun im => ∑ i, (d i * (part m i im).eval (vars z σ) +
        w σ i * (ds (part m i im)).eval (vars z σ))
  refine ⟨2*(f false * g false + f true * g true), ?_, ?_⟩
  · have h₁ := (coord_deriv z σ w d hw m false).pow 2
    have h₂ := (coord_deriv z σ w d hw m true).pow 2
    convert h₁.add h₂ using 1 <;> dsimp [coord, f, g] <;> ring
  · exact mul_contains (point_contains 2) (add_contains
      (mul_contains (vb_sound B W _ _ h hw' m false) (db_sound B W D _ _ _ h hw' hd m false))
      (mul_contains (vb_sound B W _ _ h hw' m true) (db_sound B W D _ _ _ h hw' hd m true)))



/-- The slopes of the five weights, with z held fixed. -/
def slope (z : ℝ) : Fin 5 → ℝ := ![11/20, 29/20, -3/2, -11/50, legA z * (29/20)]

private theorem affine_deriv (c d t : ℝ) :
    HasDerivAt (fun s => c + d*s) d t := by
  simpa only [id_eq, mul_one, zero_add] using
    (hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul d)

private theorem affine_sub_deriv (c d t : ℝ) :
    HasDerivAt (fun s => c - d*s) (-d) t := by
  simpa only [id_eq, mul_one, zero_sub] using
    (hasDerivAt_const t c).sub ((hasDerivAt_id t).const_mul d)

theorem small_deriv (z t : ℝ) (i : Fin 5) :
    HasDerivAt (fun s => small z s i) (slope z i) t := by
  fin_cases i
  · exact affine_deriv _ _ _
  · exact affine_deriv _ _ _
  · change HasDerivAt (fun s => nu z (yRoot z) - (3/2)*s) (-3/2) t
    simpa only [neg_div] using affine_sub_deriv (nu z (yRoot z)) (3/2) t
  · change HasDerivAt (fun s => eta z (yRoot z) - (11/50)*s) (-11/50) t
    simpa only [neg_div] using affine_sub_deriv (eta z (yRoot z)) (11/50) t
  · exact affine_deriv _ _ _
private theorem coord_correct (z t : ℝ) (w : ℝ → Fin 5 → ℝ) (m : ℕ) :
    coord z w m false t = (∑ i, w t i • columns z t m i).re ∧
    coord z w m true t = (∑ i, w t i • columns z t m i).im := by
  have hr (i : Fin 5) := congrArg Complex.re (exprs_correct z t m i)
  have hi (i : Fin 5) := congrArg Complex.im (exprs_correct z t m i)
  simp only [pointVal] at hr hi
  constructor <;>
    simp only [coord, part, Bool.false_eq_true, ↓reduceIte,
      Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      ← hr, ← hi]

theorem norm_coordinates {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) (m : ℕ) :
    (coord z (small z) m false t)^2 + (coord z (small z) m true t)^2 =
      ‖aePrefixForce z t 1 (small z t) m‖ ^ 2 := by
  rw [prefix_columns hz, Complex.sq_norm, Complex.normSq_apply,
    (coord_correct z t (small z) m).1, (coord_correct z t (small z) m).2]
  ring



/-- A negative rational enclosure certifies the actual squared prefix norm. -/
theorem negative_of_boxes {z σ : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (B W D : Fin 5 → RationalInterval)
    (h : ∀ i, (B i).Contains (vars z σ i))
    (hw : ∀ i, (W i).Contains (small z σ i))
    (hd : ∀ i, (D i).Contains (slope z i)) (m : ℕ)
    (hn : (normDerivBound B W D m).hi < 0) :
    ∃ q, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) q σ ∧ q < 0 := by
  obtain ⟨q,hq,hb⟩ := norm_deriv_sound z σ (small z) (slope z) (small_deriv z σ)
    B W D h hw hd m
  have he : (fun t => (coord z (small z) m false t)^2 + (coord z (small z) m true t)^2) =
      (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) :=
    funext fun t => norm_coordinates hz t m
  rw [he] at hq
  exact ⟨q,hq, hb.2.trans_lt (by exact_mod_cast hn)⟩

end Bellman.RightPilot.SmallDerivative
