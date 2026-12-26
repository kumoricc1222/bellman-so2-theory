import Bellman.RightPilot.SmallDerivative
import Bellman.RightPilot.Coarse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.SO2.RationalInterval
open Bellman.RightPilot.SmallDerivative Bellman.RightPilot.Scalar
noncomputable section
namespace Bellman.RightPilot.SmallDerivative

private def ti (j : Bool) : RationalInterval :=
  if j then ⟨1/200,1/100⟩ else ⟨0,1/200⟩
private def ci (j : Bool) : RationalInterval :=
  if j then ⟨1-(1/100)^2/2,1⟩ else ⟨1-(1/200)^2/2,1⟩
private def si (j : Bool) : RationalInterval :=
  if j then ⟨1/200-(1/200)^3/4,1/100⟩ else ⟨0,1/200⟩

private theorem trig_box (j : Bool) {t : ℝ} (ht : (ti j).Contains t) :
    (ci j).Contains (Real.cos t) ∧ (si j).Contains (Real.sin t) := by
  cases j
  · norm_num [ti, RationalInterval.Contains] at ht
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [Real.pi_gt_three] : t ≤ Real.pi)
    have hs' := Real.sin_le ht.1
    have hc' := Real.cos_le_one t
    norm_num [ci, si, RationalInterval.Contains]
    constructor
    · constructor <;> nlinarith [sq_nonneg (t-1/200)]
    · constructor <;> linarith
  · norm_num [ti, RationalInterval.Contains] at ht
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    have hs := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<1/200) (by norm_num : (1/200:ℝ) ≤ 1)
    have hs' := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_gt_three] : -(Real.pi/2) ≤ (1/200:ℝ))
      (by linarith [Real.pi_gt_three] : t ≤ Real.pi/2) ht.1
    have hu := Real.sin_le (by linarith : 0 ≤ t)
    have hc' := Real.cos_le_one t
    norm_num [ci, si, RationalInterval.Contains]
    constructor
    · constructor <;> nlinarith [sq_nonneg (t-1/100)]
    · constructor <;> linarith

private def bb (Z A B : RationalInterval) (j : Bool) : Fin 5 → RationalInterval :=
  ![Z,A,B,ci j,si j]
private def dd (A : RationalInterval) : Fin 5 → RationalInterval :=
  ![point (11/20), point (29/20), point (-3/2), point (-11/50), A.mul (point (29/20))]
private def ww (L N E A : RationalInterval) (j : Bool) : Fin 5 → RationalInterval :=
  fun i => (![L,N,N,E,E] : Fin 5 → RationalInterval) i |>.add ((ti j).mul (dd A i))

private theorem bb_sound {Z A B : RationalInterval} {z t : ℝ} {j : Bool}
    (hz : Z.Contains z) (ha : A.Contains (legA z)) (hb : B.Contains (legB z))
    (ht : (ti j).Contains t) : ∀ i, (bb Z A B j i).Contains (Large.vars z t i) := by
  have h := trig_box j ht
  intro i
  fin_cases i
  · exact hz
  · exact ha
  · exact hb
  · exact h.1
  · exact h.2

private theorem dd_sound {A : RationalInterval} {z : ℝ} (ha : A.Contains (legA z)) :
    ∀ i, (dd A i).Contains (slope z i) := by
  intro i
  fin_cases i
  · simpa [dd, slope] using (point_contains (11/20))
  · simpa [dd, slope] using (point_contains (29/20))
  · simpa [dd, slope] using (point_contains (-3/2))
  · simpa [dd, slope] using (point_contains (-11/50))
  · simpa [dd, slope] using mul_contains ha (point_contains (29/20))

private theorem ww_sound {L N E A : RationalInterval} {z t : ℝ} {j : Bool}
    (hl : L.Contains (lam1 z (yRoot z)+lam2 z (yRoot z)))
    (hn : N.Contains (nu z (yRoot z))) (he : E.Contains (eta z (yRoot z)))
    (ha : A.Contains (legA z)) (ht : (ti j).Contains t) :
    ∀ i, (ww L N E A j i).Contains (small z t i) := by
  have h0 := add_contains hl (mul_contains ht (point_contains (11/20)))
  have h1 := add_contains hn (mul_contains ht (point_contains (29/20)))
  have h2 := add_contains hn (mul_contains ht (point_contains (-3/2)))
  have h3 := add_contains he (mul_contains ht (point_contains (-11/50)))
  have h4 := add_contains he (mul_contains ht (mul_contains ha (point_contains (29/20))))
  intro i
  fin_cases i
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h0
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h1
  · simpa [ww, small, dd, sub_eq_add_neg, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] using h2
  · simpa [ww, small, dd, sub_eq_add_neg, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] using h3
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h4
private def masks : List ℕ := [31,255,1536,1792]

structure Data where
  Z : RationalInterval
  Y : RationalInterval
  A : RationalInterval
  B : RationalInterval
  L : RationalInterval
  N : RationalInterval
  E : RationalInterval

private def check (d : Data) : Prop :=
  yRootBoxCheck (.point d.Z.lo) d.Y = true ∧
  yRootBoxCheck (.point d.Z.hi) d.Y = true ∧
  (Scalar.Box L d.Z d.Y d.L.lo d.L.hi) ∧
  (Scalar.Box nuExpr d.Z d.Y d.N.lo d.N.hi) ∧
  (Scalar.Box etaExpr d.Z d.Y d.E.lo d.E.hi) ∧
  (0 ≤ d.A.lo ∧ 0 ≤ d.A.hi ∧ d.A.lo^2 ≤ 1-d.Z.hi ∧ 1-d.Z.lo ≤ d.A.hi^2) ∧
  (0 ≤ d.B.lo ∧ 0 ≤ d.B.hi ∧ d.B.lo^2 ≤ d.Z.lo ∧ d.Z.hi ≤ d.B.hi^2) ∧
  (∀ j : Bool, ∀ m ∈ masks, (normDerivBound (bb d.Z d.A d.B j)
    (ww d.L d.N d.E d.A j) (dd d.A) m).hi < 0)

private instance (d : Data) : Decidable (check d) := by
  unfold check
  infer_instance

private theorem sqrt_box {I : RationalInterval} {x : ℝ}
    (hl : 0 ≤ I.lo) (hh : 0 ≤ I.hi) (h1 : (I.lo : ℝ)^2 ≤ x)
    (h2 : x ≤ (I.hi : ℝ)^2) : I.Contains (Real.sqrt x) := by
  have hx : 0 ≤ x := (sq_nonneg _).trans h1
  exact ⟨(sq_le_sq₀ (by exact_mod_cast hl) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt hx]; exact h1),
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by exact_mod_cast hh)).mp
    (by rw [Real.sq_sqrt hx]; exact h2)⟩

set_option maxHeartbeats 0 in
private theorem check_sound {z t : ℝ} (d : Data)
    (lo : (6/25:ℝ) ≤ d.Z.lo) (hi : (d.Z.hi:ℝ) ≤ 1/4)
    (hz : d.Z.Contains z) (ht : t ∈ Icc (0:ℝ) (1/100)) (hc : check d) :
    ∀ m ∈ masks, ∃ q, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) q t ∧ q < 0 := by
  have hy := root_window d.Z d.Y lo hi hz hc.1 hc.2.1
  obtain ⟨_,_,hl0,hn0,he0,hA,hB,hd⟩ := hc
  have hl := hl0.sound hz hy
  have hn := hn0.sound hz hy
  have he := he0.sound hz hy
  rw [L_val] at hl
  rw [nuExpr_val] at hn
  rw [etaExpr_val] at he
  have ha : d.A.Contains (legA z) := by
    apply sqrt_box hA.1 hA.2.1
    · have h : (d.A.lo : ℝ)^2 ≤ 1-(d.Z.hi:ℝ) := by exact_mod_cast hA.2.2.1
      exact h.trans (by linarith only [hz.2])
    · have h : 1-(d.Z.lo:ℝ) ≤ (d.A.hi:ℝ)^2 := by exact_mod_cast hA.2.2.2
      exact (by linarith only [hz.1] : 1-z ≤ 1-(d.Z.lo:ℝ)).trans h
  have hb : d.B.Contains (legB z) := by
    apply sqrt_box hB.1 hB.2.1
    · have h : (d.B.lo:ℝ)^2 ≤ d.Z.lo := by exact_mod_cast hB.2.2.1
      exact h.trans hz.1
    · have h : (d.Z.hi:ℝ) ≤ (d.B.hi:ℝ)^2 := by exact_mod_cast hB.2.2.2
      exact hz.2.trans h
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo,hz.1], by linarith only [hi,hz.2]⟩
  have go (j : Bool) (hj : (ti j).Contains t) (m : ℕ) (hm : m ∈ masks) :=
    negative_of_boxes hz' (bb d.Z d.A d.B j) (ww d.L d.N d.E d.A j) (dd d.A)
      (bb_sound hz ha hb hj) (ww_sound hl hn he ha hj) (dd_sound ha) m
      (hd j m hm)
  intro m hm
  by_cases h : t ≤ 1/200
  · apply go false _ m hm
    norm_num [ti, RationalInterval.Contains]
    exact ⟨ht.1,h⟩
  · apply go true _ m hm
    norm_num [ti, RationalInterval.Contains]
    exact ⟨by linarith, ht.2⟩



private def d0 : Data := ⟨⟨6/25,6003/25000⟩, ⟨2776114/10000000,2777356/10000000⟩,
  ⟨871710/1000000,871780/1000000⟩, ⟨489897/1000000,490021/1000000⟩,
  ⟨94829/100000,95660/100000⟩, ⟨56770/100000,57179/100000⟩, ⟨49186/100000,49380/100000⟩⟩
private def d1 : Data := ⟨⟨6003/25000,3003/12500⟩, ⟨2774877/10000000,2776119/10000000⟩,
  ⟨871642/1000000,871711/1000000⟩, ⟨490020/1000000,490143/1000000⟩,
  ⟨94934/100000,95765/100000⟩, ⟨56703/100000,57113/100000⟩, ⟨49218/100000,49412/100000⟩⟩
private def d2 : Data := ⟨⟨3003/12500,6009/25000⟩, ⟨2773643/10000000,2774882/10000000⟩,
  ⟨871573/1000000,871643/1000000⟩, ⟨490142/1000000,490266/1000000⟩,
  ⟨95040/100000,95870/100000⟩, ⟨56638/100000,57047/100000⟩, ⟨49250/100000,49444/100000⟩⟩
private def d3 : Data := ⟨⟨6009/25000,1503/6250⟩, ⟨2772410/10000000,2773648/10000000⟩,
  ⟨871504/1000000,871574/1000000⟩, ⟨490265/1000000,490388/1000000⟩,
  ⟨95145/100000,95975/100000⟩, ⟨56572/100000,56981/100000⟩, ⟨49282/100000,49476/100000⟩⟩
private def d4 : Data := ⟨⟨1503/6250,12027646212601/50000000000000⟩, ⟨2771661/10000000,2772415/10000000⟩,
  ⟨871462/1000000,871505/1000000⟩, ⟨490387/1000000,490462/1000000⟩,
  ⟨95391/100000,95898/100000⟩, ⟨56598/100000,56849/100000⟩, ⟨49345/100000,49465/100000⟩⟩

set_option maxHeartbeats 0 in
theorem critical_neg {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ ([31,255,1536,1792] : List ℕ),
      ∃ q, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) q σ ∧ q < 0 := by
  have u : z ≤ (12027646212601/50000000000000 : ℝ) := by
    have h := zEvent_spec.1.2
    norm_num [zEventHi] at h
    linarith only [b,h]
  by_cases h0 : z ≤ 6003/25000
  · exact check_sound d0 (by norm_num [d0]) (by norm_num [d0])
      (by norm_num [d0, RationalInterval.Contains]; constructor <;> linarith only [a,h0]) hs
      (by decide +kernel)
  by_cases h1 : z ≤ 3003/12500
  · exact check_sound d1 (by norm_num [d1]) (by norm_num [d1])
      (by norm_num [d1, RationalInterval.Contains]; constructor <;> linarith only [h0,h1]) hs
      (by decide +kernel)
  by_cases h2 : z ≤ 6009/25000
  · exact check_sound d2 (by norm_num [d2]) (by norm_num [d2])
      (by norm_num [d2, RationalInterval.Contains]; constructor <;> linarith only [h1,h2]) hs
      (by decide +kernel)
  by_cases h3 : z ≤ 1503/6250
  · exact check_sound d3 (by norm_num [d3]) (by norm_num [d3])
      (by norm_num [d3, RationalInterval.Contains]; constructor <;> linarith only [h2,h3]) hs
      (by decide +kernel)
  exact check_sound d4 (by norm_num [d4]) (by norm_num [d4])
    (by norm_num [d4, RationalInterval.Contains]; constructor <;> linarith only [h3,u]) hs
    (by decide +kernel)

end Bellman.RightPilot.SmallDerivative
