import Bellman.SO2.S26.AdaptiveEdgeGeometry
import Bellman.SO2.S26.WeightEvent
import Bellman.RightPilot.GateGeometry

open Set Bellman.SO2 Bellman.SO2.S26
noncomputable section
namespace Bellman.RightPilot

/-- The affine perturbation in the small-angle certificate, in the order
used by aeSource. Its last coordinate follows the moving split exactly. -/
def small (z σ : ℝ) : Fin 5 → ℝ :=
  let y := yRoot z
  ![lam1 z y + lam2 z y + 11/20 * σ,
    nu z y + 29/20 * σ, nu z y - 3/2 * σ,
    eta z y - 11/50 * σ, eta z y + legA z * (29/20) * σ]

theorem split_slack (z σ : ℝ) :
    legA z * small z σ 1 - small z σ 4 = -lam2 z (yRoot z) := by
  simp [small, lam2]
  ring

theorem split_ok {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (σ : ℝ) :
    small z σ 4 ≤ legA z * small z σ 1 := by
  apply sub_nonneg.mp
  rw [split_slack]
  exact neg_nonneg.mpr (lam2_nonpos_below a b)

theorem split_tight (σ : ℝ) :
    small zEvent σ 4 = legA zEvent * small zEvent σ 1 := by
  have t := split_slack zEvent σ
  rw [zEvent_spec.2, neg_zero] at t
  exact (sub_eq_zero.mp t).symm

/-- Exact mass, including σ = 0. There is no interval slack to spend there. -/
theorem small_mass {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (σ : ℝ) :
    (small z σ 0 + small z σ 1 + small z σ 2) * (legA z * legB z) =
      totalLength z + σ / 2 * (legA z * legB z) := by
  have l : 0 < z := by linarith only [a]
  have u : z < 3/4 := by linarith only [b, zEvent_mem_slab.2]
  have h := raw_mass_identity l u (yRoot z)
  rw [(yRoot_spec l u).2, mul_zero, sub_zero] at h
  unfold totalLength
  rw [← h]
  have h2 : small z σ 2 = nu z (yRoot z) - 3/2 * σ := rfl
  rw [h2]
  simp only [small, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Interface to the geometric proof. Its inputs include all contacts and all
proper prefix inequalities, not just the finite numerical table. -/
theorem small_traversal {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (hs : 0 ≤ σ)
    {n : ℂ} {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 15 → ℕ) (k : ℕ)
    (h : aeContacts z σ n K (fun i => x (visit i)))
    (hw : ∀ i, 0 ≤ small z σ i)
    (hu : small z σ 3 ≤ small z σ 0 + legA z * small z σ 2)
    (hv : ∀ i, visit i ≤ k)
    (hm : ∀ α : ℝ, legA z * legB z ≤ supportCost (legA z) (legB z) K (cis α * n))
    (hn : ∀ j < k, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j),
      aeSource z σ n (small z σ) i‖ ≤ 1) :
    totalLength z ≤ ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ := by
  have hz : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [a], by linarith only [b, zEvent_mem_slab.2]⟩
  have t := ae_finite_mass_le_traversal hz σ x visit k _ h (small z σ)
    (hw 0) (hw 1) (hw 2) (hw 3) hu (hw 4) (split_ok a b σ) hv hm hn
  rw [small_mass a b σ] at t
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hs (by norm_num)) (mul_nonneg
      (legA_pos hz.2).le (legB_pos hz.1).le))) t

/-- Index 0 in the archive is bit 0, hence the actual prefix mask is 1. -/
theorem mask_one (z σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) :
    aePrefixForce z σ n w 1 = Gate.firstCoefficient z w • n := by
  unfold aePrefixForce
  rw [Finset.sum_eq_single (0 : Fin 15)]
  · have hb : (1 : ℕ).testBit (0 : Fin 15).val = true := by decide
    rw [if_pos hb]
    rfl
  · intro i _ h
    have hb : (1 : ℕ).testBit i.val = false := by
      have all : ∀ j : Fin 15, j ≠ 0 → (1 : ℕ).testBit j.val = false := by decide
      exact all i h
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem first_rectangle_mask_one (z σ : ℝ) (n : ℂ) (hz : 6 / 25 ≤ z)
    (hu : z ≤ 1) (hn : ‖n‖ = 1) :
    ‖aePrefixForce z σ n Gate.firstWeights 1‖ ^ 2 < 1 := by
  rw [mask_one]
  exact Gate.first_rectangle_label z n hz hu hn

/-- The extra singleton needed by the relaxed-order lemma is controlled by
mask 8192 (the unsplit weight) and the split inequalities. -/
theorem extra_mask {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (σ : ℝ) (w : Fin 5 → ℝ)
    (h0 : 0 ≤ w 4) (hs : w 4 ≤ legA z * w 1)
    (bounds : ∀ m ∈ canonical39Masks, ‖aePrefixForce z σ 1 w m‖ ≤ 1) :
    ‖aePrefixForce z σ 1 w 128‖ ≤ 1 := by
  have single : aePrefixForce z σ 1 w 8192 =
      w 1 • (cis (2 * Real.pi - S28.theta z + σ) * 1) := by
    unfold aePrefixForce
    rw [Finset.sum_eq_single (13 : Fin 15)]
    · have hb : (8192 : ℕ).testBit (13 : Fin 15).val = true := by decide
      rw [if_pos hb]
      rfl
    · intro i _ h
      have hbits : ∀ j : Fin 15, j ≠ 13 → (8192 : ℕ).testBit j.val = false := by decide
      simp [hbits i h]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have b := bounds 8192 (by decide)
  rw [single, mul_one, norm_smul, Real.norm_eq_abs, norm_cis, mul_one] at b
  have ha : legA z ≤ 1 := by nlinarith only [legA_sq hz.2.le, hz.1]
  rw [norm_aePrefixForce_128, abs_of_nonneg h0]
  exact hs.trans ((mul_le_of_le_one_right (legA_pos hz.2).le
    ((le_abs_self _).trans b)).trans ha)

/-- Pass from 39 checks in a fixed frame to a cut in any frame, including
the relaxed order case. The projection and order hypotheses are explicit. -/
theorem cut_bound {z σ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {n : ℂ} (hn : ‖n‖ = 1)
    (w : Fin 5 → ℝ) (h0 : 0 ≤ w 4) (hs : w 4 ≤ legA z * w 1)
    (bounds : ∀ m ∈ canonical39Masks, ‖aePrefixForce z σ 1 w m‖ ≤ 1)
    {order : List (Fin 15)} (ho : CyclicEndRemoval (List.finRange 15) order)
    (hFC : order.idxOf 14 < order.idxOf 7)
    {k : ℕ} (hk : 0 < k) (hk' : k < 15)
    (hS : k ≤ order.idxOf 14 ∨ order.idxOf 8 < k)
    (hp : let m := aeTo25Mask (maskOf15 (order.drop k))
      m ∈ (0 :: S27.EndpointOrder.exactMasks) ∨
        (whole11Mask ^^^ m) ∈ (0 :: S27.EndpointOrder.exactMasks)) :
    ‖∑ i ∈ Finset.univ.filter (fun i => i ∉ order.drop k), aeSource z σ n w i‖ ≤ 1 := by
  have h := ae_cuts_covered_128 ho hFC hk hk' hS hp
  have hb : ‖aePrefixForce z σ n w (maskOf15 (order.drop k))‖ ≤ 1 := by
    rw [norm_aePrefixForce_eq z σ hn, norm_aePrefixForce_canon15 hz]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      simp [aePrefixForce]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact extra_mask hz σ w h0 hs bounds
    exact bounds _ h
  have bal := ae_force_balance hz σ n w
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (fun i => i ∈ order.drop k)] at bal
  rw [eq_neg_of_add_eq_zero_right bal, norm_neg]
  simpa only [aePrefixForce, maskOf15_testBit, decide_eq_true_eq, Finset.sum_filter] using hb

end Bellman.RightPilot
