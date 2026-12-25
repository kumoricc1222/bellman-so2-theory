import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Soundness of a preconditioned contraction on a parameter box

Interval arithmetic can supply the derivative bound, the residual at the
center, and the inclusions at common endpoints. These theorems convert such
bounds into unique, compatible roots for arbitrary parameters.
-/

open Set
open scoped NNReal

namespace Bellman.Certification

variable {P : Type*}

section

variable {E : Type*} [NormedAddCommGroup E]

def newtonStep (A : E →+ E) (F : P → E → E) (z : P) (x : E) : E := x - A (F z x)

theorem newtonStep_eq_self_iff {A : E →+ E} (hA : Function.Injective A)
    (F : P → E → E) (z : P) (x : E) :
    newtonStep A F z x = x ↔ F z x = 0 := by
  unfold newtonStep
  rw [sub_eq_self]
  constructor
  · intro h
    apply hA
    simpa only [A.map_zero] using h
  · intro h
    rw [h, A.map_zero]

/-- A preconditioned Newton map that is a contraction and maps its closed box into itself. -/
structure RootBox (F : P → E → E) where
  parameters : Set P
  box : Set E
  closed_box : IsClosed box
  nonempty_box : box.Nonempty
  preconditioner : E →+ E
  injective_preconditioner : Function.Injective preconditioner
  rate : ℝ≥0
  rate_lt_one : rate < 1
  maps_into : ∀ z ∈ parameters, MapsTo (newtonStep preconditioner F z) box box
  contraction : ∀ z ∈ parameters, LipschitzOnWith rate (newtonStep preconditioner F z) box

theorem RootBox.unique {F : P → E → E} (B : RootBox F) {z : P} (hz : z ∈ B.parameters)
    {x y : E} (hx : x ∈ B.box) (hy : y ∈ B.box) (hf : F z x = 0) (hg : F z y = 0) : x = y := by
  have hab := (B.contraction z hz).dist_le_mul x hx y hy
  rw [(newtonStep_eq_self_iff B.injective_preconditioner F z x).mpr hf,
    (newtonStep_eq_self_iff B.injective_preconditioner F z y).mpr hg] at hab
  have hr : (B.rate : ℝ) < 1 := by exact_mod_cast B.rate_lt_one
  have hd : 0 ≤ dist x y := dist_nonneg
  have he : (1 - (B.rate : ℝ)) * dist x y ≤ 0 := by linarith only [hab]
  exact dist_eq_zero.mp
    ((le_of_not_gt fun h => (not_lt_of_ge he) (mul_pos (sub_pos.mpr hr) h)).antisymm hd)

theorem RootBox.existsUnique [CompleteSpace E] {F : P → E → E} (B : RootBox F)
    {z : P} (hz : z ∈ B.parameters) : ∃! x, x ∈ B.box ∧ F z x = 0 := by
  let G := newtonStep B.preconditioner F z
  have hmap : MapsTo G B.box B.box := B.maps_into z hz
  have hcon : ContractingWith B.rate (hmap.restrict G B.box B.box) :=
    ⟨B.rate_lt_one, fun x y => (B.contraction z hz) x.2 y.2⟩
  obtain ⟨x₀, hx₀⟩ := B.nonempty_box
  obtain ⟨x, hx, hfix, _, _⟩ := hcon.exists_fixedPoint' B.closed_box.isComplete hmap hx₀ (edist_ne_top _ _)
  have hf := (newtonStep_eq_self_iff B.injective_preconditioner F z x).mp hfix.eq
  exact ⟨x, ⟨hx, hf⟩, fun y hy => B.unique hz hy.1 hx hy.2 hf⟩

/-- A left image contained in the right root box identifies their roots at the common parameter. -/
theorem RootBox.eq_root_of_image_subset {F : P → E → E} (B C : RootBox F)
    {z : P} (hz : z ∈ C.parameters)
    (himage : MapsTo (newtonStep B.preconditioner F z) B.box C.box)
    {x y : E} (hx : x ∈ B.box) (hy : y ∈ C.box) (hf : F z x = 0) (hg : F z y = 0) :
    x = y := by
  have hfix := (newtonStep_eq_self_iff B.injective_preconditioner F z x).mpr hf
  exact C.unique hz (hfix ▸ himage hx) hy hf hg

/-- A residual plus a Lipschitz bound gives the box-inclusion check. -/
theorem mapsTo_closedBall_of_center {G : E → E} {c : E} {r : ℝ} (hr : 0 ≤ r)
    {k : ℝ≥0} (hLip : LipschitzOnWith k G (Metric.closedBall c r))
    (hcenter : dist (G c) c ≤ (1 - (k : ℝ)) * r) :
    MapsTo G (Metric.closedBall c r) (Metric.closedBall c r) := by
  intro x hx
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr
  have h := hLip.dist_le_mul x hx c hc
  change dist (G x) c ≤ r
  calc
    _ ≤ dist (G x) (G c) + dist (G c) c := dist_triangle _ _ _
    _ ≤ (k : ℝ) * r + (1 - (k : ℝ)) * r := by
      apply add_le_add _ hcenter
      exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) k.2)
    _ = r := by ring

end

/-- The mean-value step turns a uniform derivative enclosure on a closed ball into a root box. -/
def RootBox.of_ball_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : P → E → E) (A : E →+ E) (hA : Function.Injective A)
    (J : Set P) (c : E) (r : ℝ) (hr : 0 ≤ r) (k : ℝ≥0) (hk : k < 1)
    (deriv : P → E → E →L[ℝ] E)
    (hder : ∀ z ∈ J, ∀ x ∈ Metric.closedBall c r,
      HasFDerivWithinAt (newtonStep A F z) (deriv z x) (Metric.closedBall c r) x)
    (hnorm : ∀ z ∈ J, ∀ x ∈ Metric.closedBall c r, ‖deriv z x‖₊ ≤ k)
    (hcenter : ∀ z ∈ J, dist (newtonStep A F z c) c ≤ (1 - (k : ℝ)) * r) :
    RootBox F := by
  have hLip (z : P) (hz : z ∈ J) :
      LipschitzOnWith k (newtonStep A F z) (Metric.closedBall c r) :=
    (convex_closedBall c r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (hder z hz) (hnorm z hz)
  exact ⟨J, Metric.closedBall c r, Metric.isClosed_closedBall,
    ⟨c, Metric.mem_closedBall_self hr⟩, A, hA, k, hk,
    fun z hz => mapsTo_closedBall_of_center hr (hLip z hz) (hcenter z hz), hLip⟩

private theorem abs_row_le {a b x y k m : ℝ}
    (ha : |a| + |b| ≤ k) (hx : |x| ≤ m) (hy : |y| ≤ m) (hm : 0 ≤ m) :
    |x * a + y * b| ≤ k * m := by
  calc
    _ ≤ |x| * |a| + |y| * |b| := by
      simpa only [abs_mul] using abs_add_le (x * a) (y * b)
    _ ≤ m * |a| + m * |b| := add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg a))
      (mul_le_mul_of_nonneg_right hy (abs_nonneg b))
    _ ≤ k * m := by
      rw [← mul_add, mul_comm k m]
      exact mul_le_mul_of_nonneg_left ha hm

/-- For the sup norm on real pairs, the absolute row sums bound the derivative norm. -/
theorem pair_opNNNorm_le_of_rows (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {k : ℝ≥0}
    (h₁ : |(A (1, 0)).1| + |(A (0, 1)).1| ≤ (k : ℝ))
    (h₂ : |(A (1, 0)).2| + |(A (0, 1)).2| ≤ (k : ℝ)) :
    ‖A‖₊ ≤ k := by
  change ‖A‖ ≤ (k : ℝ)
  apply A.opNorm_le_bound k.2
  intro x
  have hAx : A x = x.1 • A (1, 0) + x.2 • A (0, 1) := by
    have hx : x.1 • (1, 0) + x.2 • (0, 1) = x := by ext <;> simp
    rw [← map_smul, ← map_smul, ← map_add, hx]
  have hx : |x.1| ≤ ‖x‖ := by simp only [Prod.norm_def, Real.norm_eq_abs, le_max_left]
  have hy : |x.2| ≤ ‖x‖ := by simp only [Prod.norm_def, Real.norm_eq_abs, le_max_right]
  have hm : 0 ≤ ‖x‖ := norm_nonneg _
  conv_lhs => rw [hAx, Prod.norm_def]
  apply max_le
  · simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Real.norm_eq_abs] using abs_row_le h₁ hx hy hm
  · simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs] using abs_row_le h₂ hx hy hm

end Bellman.Certification

