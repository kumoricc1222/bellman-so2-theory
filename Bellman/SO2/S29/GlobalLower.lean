import Bellman.SO2.Chronological
import Bellman.SO2.SupportOrder
import Bellman.SO2.S29.Lower
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sort

/-!
# S29 lower bound from chronological contacts

For a finite chain with positive width in every direction, opposite support
faces interleave. Sorting the seven contacts by their indices gives an
anchored order. The triangle inequality bounds the shortcut length even
when multiple contacts share a vertex. A chain of zero width in some
direction has a separate support estimate.
-/

open scoped ENNReal
open Set

namespace Bellman.SO2.S29

open Mark

private theorem maxAt_eq_support {xs : List ℂ} {n : ℂ} {i : Fin xs.length}
    (h : MaxAt xs.get n i) : dot n (xs.get i) = support {p | p ∈ xs} n := by
  have hK : IsCompact {p : ℂ | p ∈ xs} := (List.finite_toSet _).isCompact
  have hi : xs.get i ∈ xs := List.get_mem _ _
  apply le_antisymm (dot_le_support hK hi n)
  apply support_le ⟨xs.get i, hi⟩
  intro p hp
  obtain ⟨j, rfl⟩ := List.get_of_mem (show p ∈ xs from hp)
  exact h j

private theorem idxOf_lt_of_time_lt {m : ℕ} (time : Mark → Fin m) {order : List Mark}
    (h : order.Pairwise (fun a b => time a ≤ time b)) {a b : Mark}
    (ha : a ∈ order) (hb : b ∈ order) (ht : time a < time b) :
    order.idxOf a < order.idxOf b := by
  have ia := List.idxOf_lt_length ha
  have ib := List.idxOf_lt_length hb
  have hae := List.getElem_idxOf ia
  have hbe := List.getElem_idxOf ib
  by_contra! hne
  rcases lt_or_eq_of_le hne with hlt | heq
  · have hle := List.pairwise_iff_getElem.mp h _ _ ib ia hlt
    rw [hae, hbe] at hle
    exact (not_lt_of_ge hle) ht
  · have hh : order[order.idxOf b]'ib = order[order.idxOf a]'ia := by
      congr 1
    exact (ne_of_lt ht) (congrArg time (hae.symm.trans (hh.symm.trans hbe)))

private theorem time_sorted_has_anchor {m : ℕ} (time : Mark → Fin m)
    (hf : time F < time M) (ht : time M < time T) :
    ∃ order : List Mark, order.Perm cycle ∧ hasAnchorOrder order = true ∧
      order.Pairwise (fun a b => time a ≤ time b) := by
  let le (a b : Mark) : Bool := decide (time a ≤ time b)
  let order := cycle.mergeSort le
  have hp : order.Perm cycle := List.mergeSort_perm _ _
  have htrans (a b c : Mark) (hab : le a b) (hbc : le b c) : le a c :=
    decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal (a b : Mark) : le a b || le b a := by
    change decide (time a ≤ time b) || decide (time b ≤ time a)
    rcases le_total (time a) (time b) with hab | hba
    · simp [hab]
    · simp [hba]
  have hsorted : order.Pairwise (fun a b => time a ≤ time b) :=
    (List.sorted_mergeSort htrans htotal cycle).imp (fun h => of_decide_eq_true h)
  have hF : F ∈ order := hp.mem_iff.mpr (by decide : F ∈ cycle)
  have hM : M ∈ order := hp.mem_iff.mpr (by decide : M ∈ cycle)
  have hT : T ∈ order := hp.mem_iff.mpr (by decide : T ∈ cycle)
  refine ⟨order, hp, ?_, hsorted⟩
  exact decide_eq_true ⟨idxOf_lt_of_time_lt time hsorted hF hM hf,
    idxOf_lt_of_time_lt time hsorted hM hT ht⟩

private theorem exists_chronological_contacts (a b : ℝ) (xs : List ℂ)
    {n : ℂ} {i j k : Fin xs.length} (hij : i < j) (hjk : j < k)
    (hi : MaxAt xs.get n i) (hj : MaxAt xs.get (-n) j) (hk : MaxAt xs.get n k) :
    ∃ (pts : Mark → ℂ) (order : List Mark),
      Contacts a b {x | x ∈ xs} n pts ∧ order.Perm cycle ∧ hasAnchorOrder order = true ∧
      chainLength (order.map pts) ≤ chainLength xs := by
  haveI : Nonempty (Fin xs.length) := ⟨i⟩
  obtain ⟨ip, hp⟩ := exists_maxAt xs.get (-(secondNormal a b * n))
  obtain ⟨iq, hq⟩ := exists_maxAt xs.get (firstNormal a b * n)
  obtain ⟨ir, hr⟩ := exists_maxAt xs.get (secondNormal a b * n)
  obtain ⟨is, hs⟩ := exists_maxAt xs.get (-(firstNormal a b * n))
  let time : Mark → Fin xs.length
    | F => i
    | M => j
    | T => k
    | p => ip
    | q => iq
    | r => ir
    | s => is
  obtain ⟨order, hperm, hanchor, hsorted⟩ := time_sorted_has_anchor time hij hjk
  exact ⟨fun m => xs.get (time m), order, ⟨maxAt_eq_support hi, maxAt_eq_support hk,
    maxAt_eq_support hj, maxAt_eq_support hp, maxAt_eq_support hq, maxAt_eq_support hr,
    maxAt_eq_support hs⟩, hperm, hanchor, chainLength_map_le_of_ordered xs time order hsorted⟩

theorem supportCost_le_of_zero_width {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2 + b^2 = 1) {xs : List ℂ} {p₀ n : ℂ} (hp₀ : p₀ ∈ xs)
    (hn : ‖n‖ = 1) (hflat : ∀ p ∈ xs, dot n p = dot n p₀) :
    supportCost a b {p | p ∈ xs} n ≤ a * b * chainLength xs := by
  let K := {p : ℂ | p ∈ xs}
  let u := firstNormal a b * n
  let v := secondNormal a b * n
  have hK : IsCompact K := (List.finite_toSet _).isCompact
  have hne : K.Nonempty := ⟨p₀, hp₀⟩
  obtain ⟨p, hp, hpu⟩ := support_attained hK hne u
  obtain ⟨q, hq, hqv⟩ := support_attained hK hne v
  have hqn : dot n q = support K n := by
    refine le_antisymm (dot_le_support hK hq n) (support_le hne ?_)
    intro r hr
    rw [hflat r hr, hflat q hq]
  have hzero : dot n (p - q) = 0 := by rw [dot_sub, hflat p hp, hflat q hq, sub_self]
  have hbal : b * dot u q + a * dot v q + dot n q = 0 := by
    rw [← smul_dot, ← smul_dot, ← add_dot, ← add_dot]
    change dot (b • (firstNormal a b * n) + a • (secondNormal a b * n) + n) q = 0
    rw [normals_balance, hab, sub_self, zero_smul]
    simp [dot]
  have hu : b • u = (-b^2) • n + (a * b) • (Complex.I * n) := by
    apply Complex.ext <;>
      simp only [u, firstNormal, Complex.smul_re, Complex.smul_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        smul_eq_mul] <;> ring
  calc
    _ = b * dot u (p - q) := by
      change b * support K u + a * support K v + support K n = _
      rw [← hpu, ← hqv, ← hqn, dot_sub]
      linarith only [hbal]
    _ = a * b * dot (Complex.I * n) (p - q) := by
      rw [← smul_dot, hu, add_dot, smul_dot, smul_dot, hzero, mul_zero, zero_add]
    _ ≤ a * b * chainLength xs := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hb)
      have h := dot_le (Complex.I * n) (p - q)
      rw [norm_mul, Complex.norm_I, hn, mul_one, one_mul] at h
      exact h.trans (norm_sub_le_chainLength_of_mem hq hp)

theorem forceRadius_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : 0 < forceRadius z :=
  div_pos (mul_pos (legA_pos hz1) (D_pos hz0)) (by norm_num)

private theorem areaProduct_le_forceRadius {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    legA z * legB z ≤ forceRadius z := by
  have h : legB z ≤ D z / 3 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (D_pos hz0).le (by norm_num))).mp
    change legB z ^ 2 ≤ (D z / 3) ^ 2
    rw [legB_sq hz0, div_pow, D_sq hz0]
    unfold Q
    norm_num
    linarith only [hz1]
  unfold forceRadius
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- The finite support estimate for every nonempty chain, including coinciding and collinear points. -/
theorem finite_support_bound {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    (xs : List ℂ) (hne : xs ≠ []) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ supportCost (legA z) (legB z) {p | p ∈ xs} n ≤
      forceRadius z * chainLength xs := by
  classical
  have hz : 0 ≤ z := by linarith only [hz0]
  have hz' : z < 1 := by linarith only [hz1]
  haveI : Nonempty (Fin xs.length) := ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩
  by_cases hw : ∀ n : ℂ, ‖n‖ = 1 → ∀ i j : Fin xs.length,
      MaxAt xs.get n i → MaxAt xs.get (-n) j → i ≠ j
  · obtain ⟨n, i, j, k, hn, hij, hjk, hi, hj, hk⟩ := exists_interleaved_supports xs.get hw
    obtain ⟨pts, order, hc, hperm, hanchor, hlen⟩ :=
      exists_chronological_contacts (legA z) (legB z) xs hij hjk hi hj hk
    obtain ⟨v, hv, hs⟩ := exists_small_support_of_anchor_order hz0 hz1 hn hc hperm hanchor
    exact ⟨v, hv, hs.trans (mul_le_mul_of_nonneg_left hlen (forceRadius_pos hz hz').le)⟩
  · push_neg at hw
    obtain ⟨n, hn, i, j, hi, hj, hij⟩ := hw
    subst j
    have hflat (p : ℂ) (hp : p ∈ xs) : dot n p = dot n (xs.get i) := by
      obtain ⟨j, rfl⟩ := List.get_of_mem hp
      have h := hj j
      rw [neg_dot, neg_dot] at h
      exact le_antisymm (hi j) (le_of_neg_le_neg h)
    have hcost := supportCost_le_of_zero_width (Real.sqrt_nonneg (1-z)) (Real.sqrt_nonneg z)
      (legs_sq hz hz'.le) (List.get_mem xs i) hn hflat
    exact ⟨n, hn, hcost.trans (mul_le_mul_of_nonneg_right
      (areaProduct_le_forceRadius hz hz'.le) (chainLength_nonneg _))⟩

theorem curve_lower {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (3 * segmentLength z) ≤ length γ := by
  have hz : 0 < z := by linarith only [hz0]
  have hz' : z < 1 := by linarith only [hz1]
  have h := length_lower_of_finite_support_bound (legA_pos hz') (legB_pos hz)
    (legs_sq hz.le hz'.le) (forceRadius_pos hz.le hz') (finite_support_bound hz0 hz1) γ hγ he
  have heq : legA z * legB z / forceRadius z = 3 * segmentLength z := by
    unfold forceRadius segmentLength
    field_simp [(legA_pos hz').ne', (D_pos hz.le).ne']
    ring
  rwa [heq] at h

end Bellman.SO2.S29
