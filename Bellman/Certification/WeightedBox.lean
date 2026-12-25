import Bellman.Certification.Angular
import Mathlib.Tactic

open Set
open scoped NNReal BigOperators
noncomputable section
namespace Bellman.Certification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal change to and from dimensionless coordinates. -/
def boxDown (d : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => (d i)⁻¹ • ContinuousLinearMap.proj i)

def boxUp (d : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => d i • ContinuousLinearMap.proj i)

@[simp] theorem boxDown_apply (d x : ι → ℝ) (i : ι) : boxDown d x i = x i / d i := by
  simp [boxDown, div_eq_mul_inv, mul_comm]

@[simp] theorem boxUp_apply (d x : ι → ℝ) (i : ι) : boxUp d x i = d i * x i := by
  simp [boxUp]

theorem boxDown_up (d : ι → ℝ) (hd : ∀ i, 0 < d i) (x : ι → ℝ) :
    boxDown d (boxUp d x) = x := by
  ext i
  simp [ne_of_gt (hd i)]

theorem boxUp_down (d : ι → ℝ) (hd : ∀ i, 0 < d i) (x : ι → ℝ) :
    boxUp d (boxDown d x) = x := by
  ext i
  simp only [boxUp_apply, boxDown_apply]
  field_simp [ne_of_gt (hd i)]

def weightedBox (d c : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  (boxDown d) ⁻¹' Metric.closedBall (boxDown d c) r

theorem mem_weightedBox {d c x : ι → ℝ} (hd : ∀ i, 0 < d i) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ weightedBox d c r ↔ ∀ i, |x i - c i| ≤ r * d i := by
  change dist (boxDown d x) (boxDown d c) ≤ r ↔ _
  rw [dist_eq_norm, ← map_sub, pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro h i
    have hi := h i
    simp only [boxDown_apply, Pi.sub_apply, Real.norm_eq_abs, abs_div,
      abs_of_pos (hd i), div_le_iff₀ (hd i)] at hi
    exact hi
  · intro h i
    simp only [boxDown_apply, Pi.sub_apply, Real.norm_eq_abs, abs_div,
      abs_of_pos (hd i), div_le_iff₀ (hd i)]
    exact h i

private theorem linear_pi_expand (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    L x i = ∑ j, x j * L (Pi.single j 1) i := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : ι → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, eq_comm]
  conv_lhs => rw [hx, map_sum]
  simp [Finset.sum_apply, map_smul]

/-- Absolute weighted row sums bound the operator norm after diagonal
conjugation. Each row is scaled by the reciprocal of its output weight. -/
theorem weighted_opNorm {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) {k : ℝ≥0}
    (hrow : ∀ i, ∑ j, |L (Pi.single j 1) i| * d j ≤ (k : ℝ) * d i) :
    ‖(boxDown d).comp (L.comp (boxUp d))‖₊ ≤ k := by
  change ‖(boxDown d).comp (L.comp (boxUp d))‖ ≤ (k : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ k.2
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg k.2 (norm_nonneg _))).2
  intro i
  have hx (j : ι) : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  change ‖boxDown d (L (boxUp d x)) i‖ ≤ _
  rw [boxDown_apply, Real.norm_eq_abs, abs_div, abs_of_pos (hd i),
    div_le_iff₀ (hd i), linear_pi_expand]
  calc
    _ ≤ ∑ j, |(boxUp d x) j * L (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖x‖ * (|L (Pi.single j 1) i| * d j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [boxUp_apply, abs_mul, abs_mul, abs_of_pos (hd j)]
      calc
        _ = |x j| * (|L (Pi.single j 1) i| * d j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hx j) (mul_nonneg (abs_nonneg _) (hd j).le)
    _ = ‖x‖ * ∑ j, |L (Pi.single j 1) i| * d j := by rw [Finset.mul_sum]
    _ ≤ ‖x‖ * ((k : ℝ) * d i) := mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg _)
    _ = _ := by
      change ‖x‖ * ((k : ℝ) * d i) = ((k : ℝ) * ‖x‖) * d i
      ring

theorem boxDown_injective (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    Function.Injective (boxDown d) := by
  intro x y h
  simpa only [boxUp_down d hd] using congrArg (boxUp d) h

def boxEquation {P : Type*} (d : ι → ℝ) (F : P → (ι → ℝ) → (ι → ℝ)) :
    P → (ι → ℝ) → (ι → ℝ) := fun z y => boxDown d (F z (boxUp d y))

def boxPreconditioner (d : ι → ℝ) (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    (ι → ℝ) →+ (ι → ℝ) :=
  ((boxDown d).comp (A.comp (boxUp d))).toLinearMap.toAddMonoidHom

theorem boxNewton_eq {P : Type*} (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (F : P → (ι → ℝ) → (ι → ℝ)) (z : P) (y : ι → ℝ) :
    newtonStep (boxPreconditioner d A) (boxEquation d F) z y =
      boxDown d (newtonStep A.toLinearMap.toAddMonoidHom F z (boxUp d y)) := by
  simp [newtonStep, boxPreconditioner, boxEquation, map_sub, boxUp_down d hd, boxDown_up d hd]

/-- A family of preconditioned equations on a weighted closed box has a
unique root for each parameter. The derivative and residual bounds are
in original coordinates, with a common positive diagonal weight. -/
theorem weighted_existsUnique {P : Type*} (d c : ι → ℝ) (hd : ∀ i, 0 < d i)
    (r : ℝ) (hr : 0 ≤ r) (k : ℝ≥0) (hk : k < 1)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hA : Function.Injective A)
    (F : P → (ι → ℝ) → (ι → ℝ)) (J : Set P)
    (L : P → (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hder : ∀ z ∈ J, ∀ x ∈ weightedBox d c r,
      HasFDerivAt (newtonStep A.toLinearMap.toAddMonoidHom F z) (L z x) x)
    (hrow : ∀ z ∈ J, ∀ x ∈ weightedBox d c r, ∀ i,
      ∑ j, |L z x (Pi.single j 1) i| * d j ≤ (k : ℝ) * d i)
    (hcenter : ∀ z ∈ J, dist (boxDown d (newtonStep A.toLinearMap.toAddMonoidHom F z c))
      (boxDown d c) ≤ (1-(k : ℝ))*r) :
    ∀ z ∈ J, ∃! x, x ∈ weightedBox d c r ∧ F z x = 0 := by
  let D := boxDown d
  let U := boxUp d
  let A' := boxPreconditioner d A
  let F' := boxEquation d F
  have di : Function.Injective D := boxDown_injective d hd
  have ai : Function.Injective A' := by
    intro x y h
    change D (A (U x)) = D (A (U y)) at h
    have e := hA (di h)
    simpa only [D, U, boxDown_up d hd] using congrArg D e
  let L' := fun z y => D.comp ((L z (U y)).comp U)
  have box_mem (y : ι → ℝ) (hy : y ∈ Metric.closedBall (D c) r) :
      U y ∈ weightedBox d c r := by
    change D (U y) ∈ Metric.closedBall (D c) r
    simpa only [D, U, boxDown_up d hd] using hy
  have hder' : ∀ z ∈ J, ∀ y ∈ Metric.closedBall (D c) r,
      HasFDerivWithinAt (newtonStep A' F' z) (L' z y) (Metric.closedBall (D c) r) y := by
    intro z hz y hy
    have e := ((boxDown d).hasFDerivAt.comp y
      ((hder z hz (U y) (box_mem y hy)).comp y (boxUp d).hasFDerivAt))
    have eqf : (fun y => D (newtonStep A.toLinearMap.toAddMonoidHom F z (U y))) =
        newtonStep A' F' z := by
      funext y
      exact (boxNewton_eq d hd A F z y).symm
    have e' : HasFDerivWithinAt (fun y => D (newtonStep A.toLinearMap.toAddMonoidHom F z (U y)))
      (L' z y) (Metric.closedBall (D c) r) y := e.hasFDerivWithinAt
    rwa [eqf] at e'
  have hnorm : ∀ z ∈ J, ∀ y ∈ Metric.closedBall (D c) r, ‖L' z y‖₊ ≤ k := by
    intro z hz y hy
    exact weighted_opNorm hd _ (hrow z hz _ (box_mem y hy))
  have hcen : ∀ z ∈ J, dist (newtonStep A' F' z (D c)) (D c) ≤ (1-(k : ℝ))*r := by
    intro z hz
    rw [show newtonStep A' F' z (D c) =
      D (newtonStep A.toLinearMap.toAddMonoidHom F z c) by
        dsimp only [A', F', D]
        rw [boxNewton_eq d hd, boxUp_down d hd]]
    exact hcenter z hz
  let B := RootBox.of_ball_derivative F' A' ai J (D c) r hr k hk L' hder' hnorm hcen
  intro z hz
  obtain ⟨y,⟨hy,he⟩,hu⟩ := B.existsUnique hz
  change y ∈ Metric.closedBall (D c) r at hy
  have he' : F z (U y) = 0 := by
    apply di
    simpa only [F', boxEquation, D, U, map_zero] using he
  refine ⟨U y,⟨box_mem y hy,he'⟩,?_⟩
  intro x hx
  have hx' : D x ∈ B.box ∧ F' z (D x) = 0 := by
    refine ⟨hx.1,?_⟩
    simpa only [F', boxEquation, D, U, boxUp_down d hd, hx.2, map_zero]
  have eq : D x = y := hu (D x) hx'
  simpa only [D, U, boxUp_down d hd] using congrArg U eq

/-- Roots in different boxes agree when a single weighted contraction
controls the preconditioned map on a convex domain containing both. -/
theorem weighted_eq_of_fixed (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (G : (ι → ℝ) → (ι → ℝ)) (L : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hder : ∀ x ∈ S, HasFDerivAt G (L x) x) (k : ℝ≥0) (hk : k < 1)
    (hrow : ∀ x ∈ S, ∀ i, ∑ j, |L x (Pi.single j 1) i| * d j ≤ (k : ℝ) * d i)
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (fx : G x = x) (fy : G y = y) :
    x = y := by
  let D := boxDown d
  let U := boxUp d
  let H := fun v => D (G (U v))
  let S' := (U : (ι → ℝ) → (ι → ℝ)) ⁻¹' S
  let L' := fun v => D.comp ((L (U v)).comp U)
  have hs' : Convex ℝ S' := hS.linear_preimage U.toLinearMap
  have hd' : ∀ v ∈ S', HasFDerivWithinAt H (L' v) S' v := by
    intro v hv
    exact (((boxDown d).hasFDerivAt.comp v
      ((hder _ hv).comp v (boxUp d).hasFDerivAt))).hasFDerivWithinAt
  have hn' : ∀ v ∈ S', ‖L' v‖₊ ≤ k := by
    intro v hv
    exact weighted_opNorm hd _ (hrow _ hv)
  have hl : LipschitzOnWith k H S' :=
    hs'.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hd' hn'
  have hx' : D x ∈ S' := by
    change U (D x) ∈ S
    simpa only [D, U, boxUp_down d hd] using hx
  have hy' : D y ∈ S' := by
    change U (D y) ∈ S
    simpa only [D, U, boxUp_down d hd] using hy
  have hf : H (D x) = D x := by simp only [H, D, U, boxUp_down d hd, fx]
  have hg : H (D y) = D y := by simp only [H, D, U, boxUp_down d hd, fy]
  have b := hl.dist_le_mul (D x) hx' (D y) hy'
  rw [hf,hg] at b
  apply boxDown_injective d hd
  by_contra h
  have hp : 0 < dist (D x) (D y) := dist_pos.mpr h
  have hk' : (k : ℝ) < 1 := by exact_mod_cast hk
  nlinarith

/-- Two zeros of the same equation coincide under a common derivative
bound on the preconditioned map over a convex set containing both. -/
theorem weighted_eq_of_roots {P : Type*} (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (S : Set (ι → ℝ)) (hS : Convex ℝ S) (A : (ι → ℝ) →+ (ι → ℝ))
    (F : P → (ι → ℝ) → (ι → ℝ)) (z : P)
    (L : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hder : ∀ x ∈ S, HasFDerivAt (newtonStep A F z) (L x) x)
    (k : ℝ≥0) (hk : k < 1)
    (hrow : ∀ x ∈ S, ∀ i, ∑ j, |L x (Pi.single j 1) i| * d j ≤ (k : ℝ) * d i)
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (fx : F z x = 0) (fy : F z y = 0) :
    x = y :=
  weighted_eq_of_fixed d hd S hS (newtonStep A F z) L hder k hk hrow hx hy
    (by simp [newtonStep, fx]) (by simp [newtonStep, fy])

end Bellman.Certification








