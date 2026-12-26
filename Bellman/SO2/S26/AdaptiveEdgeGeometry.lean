import Bellman.SO2.S26.AdaptiveEdge
import Bellman.SO2.S27.EndpointOrder
import Mathlib.Topology.Connected.Basic

/-!
# Adaptive supporting-edge selection and 3-forest 15-label geometry (`[6/25, zEvent]`)

Formalizes:
1. The 15-label 3-forest calibration `aeSource z σ n w` and its exact force balance
   `ae_force_balance` and work lower bound `ae_finite_mass_le_traversal`.
2. The Supporting-Edge Selection Lemma `adaptive_contacts_or_non_template`:
   for any shortest extreme-vertex traversal with `S28.Anchors`, either one of the
   10 non-template finite gate groups (`g < 10`) covers all cuts, or (`g = 10`)
   the contiguous unvisited/visited boundary separation at `F` produces an adaptive
   supporting-edge angle `σ ∈ [0, θ]` with `S < F < C` and `F < M < T`.
3. Reduction of all `g = 10` cuts to `0 :: canonical39Masks` via a 210-arc kernel check.
-/

namespace Bellman.SO2.S26

open Set
open scoped Bellman.SO2.S28

/-! ### 15-label 3-forest calibration (`TpWvqJMCSrUsHhF`) -/

def aeTo25 : Fin 15 → Option (Fin 25)
  | 0 => some 0
  | 1 => some 3
  | 2 => some 5
  | 3 => none
  | 4 => some 8
  | 5 => some 9
  | 6 => some 12
  | 7 => none
  | 8 => none
  | 9 => some 15
  | 10 => some 17
  | 11 => some 20
  | 12 => some 21
  | 13 => none
  | 14 => some 24

/-- Outward support direction for each of the 15 active marks (`TpWvqJMCSrUsHhF`)
with adaptive edge angle `σ` relative to `n = cis A.angle`. -/
noncomputable def aeDirection (z σ : ℝ) (n : ℂ) (i : Fin 15) : ℂ :=
  let θ := S28.theta z
  let arg : ℝ := match i with
    | 0 => 0
    | 1 => θ
    | 2 => Real.pi / 2
    | 3 => Real.pi / 2 + σ
    | 4 => θ + Real.pi / 2
    | 5 => Real.pi - θ
    | 6 => Real.pi
    | 7 => Real.pi + σ
    | 8 => Real.pi + σ
    | 9 => θ + Real.pi
    | 10 => 3 * Real.pi / 2
    | 11 => θ + 3 * Real.pi / 2
    | 12 => 2 * Real.pi - θ
    | 13 => 2 * Real.pi - θ + σ
    | 14 => 2 * Real.pi
  cis arg * n

/-- Force at each of the 15 labels for `(ℓ, μ, ϑ, η_N, ξ) = (w 0, w 1, w 2, w 3, w 4)`. -/
noncomputable def aeSource (z σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) (i : Fin 15) : ℂ :=
  let a := legA z
  let b := legB z
  let θ := S28.theta z
  match i with
  | 0 => (w 0 + a * w 2 - w 3) • n
  | 4 => (w 0 * b) • (cis (θ + Real.pi / 2) * n)
  | 9 => (w 0 * a) • (cis (θ + Real.pi) * n)
  | 13 => w 1 • (cis (2 * Real.pi - θ + σ) * n)
  | 3 => (w 1 * b) • (cis (Real.pi / 2 + σ) * n)
  | 8 => (w 1 * a - w 4) • (cis (Real.pi + σ) * n)
  | 5 => w 2 • (cis (Real.pi - θ) * n)
  | 10 => (w 2 * b) • (cis (3 * Real.pi / 2) * n)
  | 14 => w 3 • n
  | 7 => w 4 • (cis (Real.pi + σ) * n)
  | _ => 0

noncomputable def aePrefixForce (z σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) (mask : ℕ) : ℂ :=
  ∑ i : Fin 15, if mask.testBit i.val then aeSource z σ n w i else 0

private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (g : Fin 15 → M) :
    (∑ i : Fin 15, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := by
  have h : (Finset.univ : Finset (Fin 15)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 15)) := by decide
  simp [Finset.sum, h, add_assoc]

theorem ae_force_balance {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) :
    ∑ i : Fin 15, aeSource z σ n w i = 0 := by
  have hsin : Real.sin (S28.theta z) = legB z := S28.theta_sin hz
  have hcos : Real.cos (S28.theta z) = legA z := S28.theta_cos hz
  have hsq : legA z ^ 2 + legB z ^ 2 = 1 := legs_sq hz.1.le hz.2.le
  have h0 : n + (legB z • (cis (S28.theta z + Real.pi / 2) * n)) +
      (legA z • (cis (S28.theta z + Real.pi) * n)) = 0 := by
    apply Complex.ext
    · simp [cis_re, cis_im, Real.cos_add, Real.sin_add, hsin, hcos, Complex.mul_re,
        Complex.mul_im, Complex.smul_re, Complex.smul_im]
      linear_combination -n.re * hsq
    · simp [cis_re, cis_im, Real.cos_add, Real.sin_add, hsin, hcos, Complex.mul_re,
        Complex.mul_im, Complex.smul_re, Complex.smul_im]
      linear_combination -n.im * hsq
  have h1 : cis (2 * Real.pi - S28.theta z + σ) * n +
      legB z • (cis (Real.pi / 2 + σ) * n) +
      legA z • (cis (Real.pi + σ) * n) = 0 := by
    apply Complex.ext <;>
      simp [cis_re, cis_im, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
        hsin, hcos, Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im] <;> ring
  have h3c : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have h3s : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]
  have h2 : cis (Real.pi - S28.theta z) * n +
      legB z • (cis (3 * Real.pi / 2) * n) +
      legA z • n = 0 := by
    apply Complex.ext <;>
      (simp [cis_re, cis_im, Real.cos_sub, Real.sin_sub,
        hsin, hcos, Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im];
       try rw [h3c, h3s]; ring)
  have hsum : (∑ i : Fin 15, aeSource z σ n w i) =
      w 0 • (n + legB z • (cis (S28.theta z + Real.pi / 2) * n) +
        legA z • (cis (S28.theta z + Real.pi) * n)) +
      w 1 • (cis (2 * Real.pi - S28.theta z + σ) * n +
        legB z • (cis (Real.pi / 2 + σ) * n) +
        legA z • (cis (Real.pi + σ) * n)) +
      w 2 • (cis (Real.pi - S28.theta z) * n +
        legB z • (cis (3 * Real.pi / 2) * n) +
        legA z • n) := by
    rw [sum_fin15]; dsimp only [aeSource]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.smul_re, Complex.smul_im, Complex.zero_re, Complex.zero_im, smul_eq_mul] <;> ring
  rw [hsum, h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

def aeContacts (z σ : ℝ) (n : ℂ) (K : Set ℂ) (pt : Fin 15 → ℂ) : Prop :=
  (∀ i : Fin 15, dot (aeDirection z σ n i) (pt i) = support K (aeDirection z σ n i)) ∧
  dot n (pt 14) = dot n (pt 0) ∧
  dot (cis (Real.pi + σ) * n) (pt 7) = dot (cis (Real.pi + σ) * n) (pt 8)

theorem ae_finite_mass_le_traversal {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (σ : ℝ) {n : ℂ}
    {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 15 → ℕ) (k : ℕ) (m : ℝ)
    (h : aeContacts z σ n K (fun i => x (visit i)))
    (w : Fin 5 → ℝ)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw2 : 0 ≤ w 2)
    (hw3 : 0 ≤ w 3) (hw3u : w 3 ≤ w 0 + legA z * w 2)
    (hw4 : 0 ≤ w 4) (hw4u : w 4 ≤ legA z * w 1)
    (hvisit : ∀ i, visit i ≤ k)
    (hm : ∀ α : ℝ, m ≤ supportCost (legA z) (legB z) K (cis α * n))
    (hn : ∀ j < k, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j),
      aeSource z σ n w i‖ ≤ 1) :
    (w 0 + w 1 + w 2) * m ≤ ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ := by
  have hwork := finite_sources_work_le x visit (aeSource z σ n w) k 1
    hvisit (ae_force_balance hz σ n w) hn
  simp only [one_mul] at hwork
  have hsum_eq : ∑ i : Fin 15, dot (aeSource z σ n w i) (x (visit i)) =
      w 0 * supportCost (legA z) (legB z) K (cis 0 * n) +
      w 1 * supportCost (legA z) (legB z) K (cis (-S28.theta z + σ) * n) +
      w 2 * supportCost (legA z) (legB z) K (cis (Real.pi - S28.theta z) * n) := by
    have hs (i : Fin 15) := h.1 i
    have hFT : dot n (x (visit 14)) = dot n (x (visit 0)) := h.2.1
    have hCS : dot (cis (Real.pi + σ) * n) (x (visit 7)) =
        dot (cis (Real.pi + σ) * n) (x (visit 8)) := h.2.2
    have hfn : firstNormal (legA z) (legB z) = cis (S28.theta z + Real.pi / 2) := by
      apply Complex.ext <;> simp [firstNormal, Real.cos_add, Real.sin_add,
        S28.theta_sin hz, S28.theta_cos hz]
    have hsn : secondNormal (legA z) (legB z) = cis (S28.theta z + Real.pi) := by
      apply Complex.ext <;> simp [secondNormal, Real.cos_add, Real.sin_add,
        S28.theta_sin hz, S28.theta_cos hz]
    have hc0 : supportCost (legA z) (legB z) K (cis 0 * n) =
        legB z * support K (aeDirection z σ n 4) +
        legA z * support K (aeDirection z σ n 9) +
        support K (aeDirection z σ n 0) := by
      unfold supportCost aeDirection
      dsimp only
      rw [hfn, hsn, cis_zero, one_mul, mul_comm (cis (S28.theta z + Real.pi / 2)) n,
        mul_comm (cis (S28.theta z + Real.pi)) n]
    have hc1 : supportCost (legA z) (legB z) K (cis (-S28.theta z + σ) * n) =
        legB z * support K (aeDirection z σ n 3) +
        legA z * support K (aeDirection z σ n 8) +
        support K (aeDirection z σ n 13) := by
      unfold supportCost aeDirection
      dsimp only
      have e1 : cis (2 * Real.pi - S28.theta z + σ) = cis (-S28.theta z + σ) := by
        rw [show 2 * Real.pi - S28.theta z + σ = (-S28.theta z + σ) + 2 * Real.pi by ring, cis_periodic]
      have e2 : firstNormal (legA z) (legB z) * (cis (-S28.theta z + σ) * n) =
          cis (Real.pi / 2 + σ) * n := by
        rw [hfn, ← mul_assoc, ← cis_add]
        congr 1; ring_nf
      have e3 : secondNormal (legA z) (legB z) * (cis (-S28.theta z + σ) * n) =
          cis (Real.pi + σ) * n := by
        rw [hsn, ← mul_assoc, ← cis_add]
        congr 1; ring_nf
      rw [e1, e2, e3]
    have hc2 : supportCost (legA z) (legB z) K (cis (Real.pi - S28.theta z) * n) =
        legB z * support K (aeDirection z σ n 10) +
        legA z * support K (aeDirection z σ n 0) +
        support K (aeDirection z σ n 5) := by
      unfold supportCost aeDirection
      dsimp only
      have e2 : firstNormal (legA z) (legB z) * (cis (Real.pi - S28.theta z) * n) =
          cis (3 * Real.pi / 2) * n := by
        rw [hfn, ← mul_assoc, ← cis_add]
        congr 1; congr 1; ring
      have e3 : secondNormal (legA z) (legB z) * (cis (Real.pi - S28.theta z) * n) =
          cis 0 * n := by
        rw [hsn, ← mul_assoc, ← cis_add, show S28.theta z + Real.pi + (Real.pi - S28.theta z) =
          0 + 2 * Real.pi by ring, cis_periodic]
      rw [e2, e3]
    rw [hc0, hc1, hc2, ← hs 0, ← hs 3, ← hs 4, ← hs 5, ← hs 8, ← hs 9, ← hs 10, ← hs 13]
    rw [sum_fin15]; dsimp only [aeSource]
    have hd0 (y : ℂ) : dot 0 y = 0 := by simp [dot]
    have he1 : cis (2 * Real.pi - S28.theta z + σ) = cis (-S28.theta z + σ) := by
      rw [show 2 * Real.pi - S28.theta z + σ = (-S28.theta z + σ) + 2 * Real.pi by ring, cis_periodic]
    simp only [aeDirection, cis_zero, one_mul, dot_add, dot_sub, smul_dot, hd0, he1] at hFT hCS ⊢
    rw [hFT, hCS]
    ring
  have hm0 := mul_le_mul_of_nonneg_left (hm 0) hw0
  have hm1 := mul_le_mul_of_nonneg_left (hm (-S28.theta z + σ)) hw1
  have hm2 := mul_le_mul_of_nonneg_left (hm (Real.pi - S28.theta z)) hw2
  linarith only [hwork, hsum_eq, hm0, hm1, hm2]

/-! ### 210-arc combinatorial reduction of `g = 10` (`S < F < C`, `F < M < T`) to `canonical39Masks` -/

def strip15 (first len : ℕ) : List (Fin 15) :=
  (List.range len).map (fun j => ⟨(first + j) % 15, Nat.mod_lt _ (by decide)⟩)

def maskOf15 (xs : List (Fin 15)) : ℕ :=
  xs.foldl (fun m i => m ||| (1 <<< i.val)) 0

def canon15 (m : ℕ) : ℕ := min m (32767 ^^^ m)

def aeTo25Mask (m15 : ℕ) : ℕ :=
  (List.finRange 15).foldl (fun m i =>
    if m15.testBit i.val then
      match aeTo25 i with
      | some j => m ||| (1 <<< j.val)
      | none => m
    else m) 0

def whole11Mask : ℕ := aeTo25Mask 32767

def aeArcCheck : Bool :=
  (List.range 15).all fun first =>
    (List.range 14).all fun len0 =>
      let len := len0 + 1
      if first = 7 ∧ len = 1 then true
      else
        let m15 := maskOf15 (strip15 first len)
        if !m15.testBit 14 && m15.testBit 8 then true
        else if m15.testBit 14 && !m15.testBit 7 then true
        else
          let m25 := aeTo25Mask m15
          let ex := 0 :: S27.EndpointOrder.exactMasks
          if !(m25 ∈ ex ∨ (whole11Mask ^^^ m25) ∈ ex) then true
          else canon15 m15 ∈ 0 :: canonical39Masks

private theorem aeArcCheck_true : aeArcCheck = true := by decide +kernel

def aeArcCheck128 : Bool :=
  (List.range 15).all fun first =>
    (List.range 14).all fun len0 =>
      let len := len0 + 1
      let m15 := maskOf15 (strip15 first len)
      if !m15.testBit 14 && m15.testBit 8 then true
      else if m15.testBit 14 && !m15.testBit 7 then true
      else
        let m25 := aeTo25Mask m15
        let ex := 0 :: S27.EndpointOrder.exactMasks
        if !(m25 ∈ ex ∨ (whole11Mask ^^^ m25) ∈ ex) then true
        else canon15 m15 ∈ 0 :: 128 :: canonical39Masks

private theorem aeArcCheck128_true : aeArcCheck128 = true := by decide +kernel

private lemma endRemoval_perm {α : Type*} {xs ys : List α} (h : EndRemoval xs ys) : ys.Perm xs := by
  induction h with
  | nil => exact .refl _
  | front a _ ih => exact ih.cons a
  | back a _ ih => exact (ih.cons a).trans (List.perm_append_singleton a _).symm

private lemma endRemoval_drop_mem_contiguous {α : Type*} {xs ys : List α}
    (h : EndRemoval xs ys) (k : ℕ) :
    ∃ pre mid suf, xs = pre ++ mid ++ suf ∧ (ys.drop k).Perm mid := by
  induction h generalizing k with
  | nil => exact ⟨[], [], [], rfl, by simp⟩
  | front a h ih =>
    cases k with
    | zero => exact ⟨[], _, [], by simp, (endRemoval_perm h).cons a⟩
    | succ k =>
      obtain ⟨pre, mid, suf, hxs, hp⟩ := ih k
      exact ⟨a :: pre, mid, suf, by simp [hxs], by simpa using hp⟩
  | back a h ih =>
    cases k with
    | zero =>
      exact ⟨[], _, [], by simp, ((endRemoval_perm h).cons a).trans (List.perm_append_singleton a _).symm⟩
    | succ k =>
      obtain ⟨pre, mid, suf, hxs, hp⟩ := ih k
      exact ⟨pre, mid, suf ++ [a], by simp [hxs, List.append_assoc], by simpa using hp⟩

private lemma strip15_append_mod (a len₁ len₂ : ℕ) :
    strip15 a len₁ ++ strip15 ((a + len₁) % 15) len₂ = strip15 a (len₁ + len₂) := by
  unfold strip15
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  ext
  simp [Nat.mod_add_mod, add_assoc]

private lemma finRange15_eq_strip (n : ℕ) (hn : n ≤ 15) :
    (List.finRange 15).take n = strip15 0 n ∧
    (List.finRange 15).drop n = strip15 n (15 - n) := by
  constructor
  · apply List.ext_getElem
    · simp [strip15, hn]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_finRange, strip15, List.getElem_map, List.getElem_range]
      simp only [List.length_take, List.length_finRange, min_eq_left hn] at hi1
      ext; simp [Nat.mod_eq_of_lt (by omega : i < 15)]
  · apply List.ext_getElem
    · simp [strip15, hn]
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_finRange, strip15, List.getElem_map, List.getElem_range]
      simp only [List.length_drop, List.length_finRange] at hi1
      ext; simp [Nat.mod_eq_of_lt (by omega : n + i < 15)]

private lemma cyclicEndRemoval_drop_strip15 {order : List (Fin 15)}
    (h : CyclicEndRemoval (List.finRange 15) order) {k : ℕ} (hk0 : 0 < k) (hk1 : k < 15) :
    ∃ first len, first < 15 ∧ 1 ≤ len ∧ len ≤ 14 ∧ (order.drop k).Perm (strip15 first len) := by
  obtain ⟨left, right, a, rest, hcyc, rfl, hrem⟩ := h
  have hlen_c : (left ++ a :: right).length = 15 := by rw [← hcyc]; simp
  have hlen_l : left.length < 15 := by simp at hlen_c; omega
  have h1 := finRange15_eq_strip left.length hlen_l.le
  have h2 := finRange15_eq_strip (left.length + 1) (by omega)
  have hleft : left = strip15 0 left.length := by
    have := congrArg (List.take left.length) hcyc
    rw [List.take_left' rfl] at this
    exact this.symm.trans h1.1
  have hright : right = strip15 (left.length + 1) (15 - (left.length + 1)) := by
    have := congrArg (List.drop (left.length + 1)) hcyc
    have hdrop : (left ++ a :: right).drop (left.length + 1) = right := by
      rw [show left ++ a :: right = (left ++ [a]) ++ right by simp, List.drop_left' (by simp)]
    rw [hdrop] at this
    exact this.symm.trans h2.2
  let m := left.length
  change left = strip15 0 m at hleft
  change right = strip15 (m + 1) (15 - (m + 1)) at hright
  have hrl : right ++ left = strip15 (m + 1) 14 := by
    rw [hright, hleft]
    have hmod : (m + 1 + (15 - (m + 1))) % 15 = 0 := by
      have : m + 1 + (15 - (m + 1)) = 15 := by omega
      rw [this]
    nth_rw 1 [← hmod]
    rw [strip15_append_mod]
    congr 1; omega
  obtain ⟨pre, mid, suf, hseq, hp⟩ := endRemoval_drop_mem_contiguous hrem (k - 1)
  have hdrop_eq : ((a :: rest).drop k) = rest.drop (k - 1) := by
    cases k with | zero => omega | succ m => simp
  rw [hdrop_eq]
  rw [hrl] at hseq
  have hlen_seq : (pre ++ mid ++ suf).length = 14 := by
    rw [← hseq]; simp [strip15]
  have hlen_mid : mid.length = 15 - k := by
    have hperm_len := hp.length_eq
    have hord_len : rest.length = 14 := by
      have := (endRemoval_perm hrem).length_eq
      rw [hrl] at this; simpa [strip15] using this
    simp [List.length_drop, hord_len] at hperm_len
    omega
  have hmid_eq : mid = strip15 ((left.length + 1 + pre.length) % 15) mid.length := by
    have hdrop' := congrArg (List.drop pre.length) hseq
    rw [List.append_assoc, List.drop_left' rfl] at hdrop'
    have htake' := congrArg (List.take mid.length) hdrop'
    rw [List.take_left' rfl] at htake'
    rw [← htake']
    apply List.ext_getElem
    · simp [strip15]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_drop, strip15, List.getElem_map, List.getElem_range]
      ext; simp [m, Nat.add_assoc, Nat.mod_add_mod]
  refine ⟨(left.length + 1 + pre.length) % 15, mid.length, Nat.mod_lt _ (by decide), by omega, by omega, ?_⟩
  rwa [← hmid_eq]

private lemma one_testBit (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => decide
  | succ d =>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero d))]

lemma maskOf15_perm {xs ys : List (Fin 15)} (h : xs.Perm ys) :
    maskOf15 xs = maskOf15 ys := by
  have hbit : ∀ k : ℕ, (maskOf15 xs).testBit k = (maskOf15 ys).testBit k := by
    intro k
    have hfold : ∀ (l : List (Fin 15)) (acc : ℕ),
        (l.foldl (fun m i => m ||| (1 <<< i.val)) acc).testBit k =
          (acc.testBit k || decide (∃ i ∈ l, i.val = k)) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc
        rw [List.foldl_cons, ih]
        simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, ge_iff_le]
        by_cases hk : a.val ≤ k
        · have h1 : (1 : ℕ).testBit (k - a.val) = decide (k = a.val) := by
            rw [one_testBit]; simp [show k - a.val = 0 ↔ k = a.val by omega]
          simp only [hk, decide_true, Bool.true_and, h1, Bool.or_assoc]
          by_cases hk2 : k = a.val
          · simp [hk2, List.mem_cons]
          · simp [hk2, Ne.symm hk2, List.mem_cons]
        · have hne : a.val ≠ k := by omega
          simp [hk, hne, List.mem_cons]
    simp only [maskOf15, hfold, Nat.zero_testBit, Bool.false_or, h.mem_iff]
  exact Nat.eq_of_testBit_eq hbit

lemma maskOf15_testBit {xs : List (Fin 15)} {i : Fin 15} :
    (maskOf15 xs).testBit i.val = decide (i ∈ xs) := by
  have hfold : ∀ (l : List (Fin 15)) (acc : ℕ),
      (l.foldl (fun m j => m ||| (1 <<< j.val)) acc).testBit i.val =
        (acc.testBit i.val || decide (∃ j ∈ l, j = i)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hle : a.val ≤ i.val
      · have h1 : (1 : ℕ).testBit (i.val - a.val) = decide (a = i) := by
          rw [one_testBit]; simp [Fin.ext_iff, show i.val - a.val = 0 ↔ a.val = i.val by omega]
        simp [hle, h1, List.mem_cons, Bool.or_assoc, eq_comm]
      · have hne : i ≠ a := fun h => hle (by subst h; exact le_rfl)
        simp [hle, hne, List.mem_cons]
  simp [maskOf15, hfold, Nat.zero_testBit]

private lemma drop_ne_singleton_seven {order : List (Fin 15)}
    (h : CyclicEndRemoval (List.finRange 15) order)
    (h14_6 : order.idxOf 14 < order.idxOf 6) (h6_0 : order.idxOf 6 < order.idxOf 0)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k < 15) :
    ¬ (order.drop k).Perm [7] := by
  intro hp
  have hlen : (order.drop k).length = 1 := by rw [hp.length_eq]; simp
  have hord_len : order.length = 15 := by
    have := h.perm.length_eq; simpa using this
  have hk14 : k = 14 := by simp [List.length_drop, hord_len] at hlen; omega
  subst hk14
  have hnd : order.Nodup := h.perm.nodup_iff.mpr (List.nodup_finRange 15)
  have hmem7 : (7 : Fin 15) ∈ order.drop 14 := hp.mem_iff.mpr (by simp)
  have hidx7 : order.idxOf 7 = 14 := by
    have hget : order[14] = 7 := by
      have h7 := List.mem_iff_getElem.mp hmem7
      obtain ⟨j, hj, hjeq⟩ := h7
      simp at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hjeq
    rw [← hget, List.idxOf_getElem hnd]
  -- At step k = order.idxOf 6 (< order.idxOf 0 < 15), 14 is already dropped, while 0 and 7 remain!
  have h0_mem : (0 : Fin 15) ∈ order := h.perm.mem_iff.mpr (by simp)
  have h6_mem : (6 : Fin 15) ∈ order := h.perm.mem_iff.mpr (by simp)
  have h14_mem : (14 : Fin 15) ∈ order := h.perm.mem_iff.mpr (by simp)
  have h0_lt : order.idxOf 0 < 15 := (List.idxOf_lt_length h0_mem).trans_eq hord_len
  have h6_lt : order.idxOf 6 + 1 < 15 := by omega
  obtain ⟨first, len, hfirst, hlen1, hlen14, hstrip⟩ := cyclicEndRemoval_drop_strip15 h (Nat.succ_pos _) h6_lt
  have hdrop_mem : ∀ x : Fin 15, x ∈ order.drop (order.idxOf 6 + 1) ↔ order.idxOf 6 < order.idxOf x := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_drop]
      rw [List.idxOf_getElem hnd]
      omega
    · intro hx
      have hx_mem : x ∈ order := h.perm.mem_iff.mpr (by simp)
      have hx_lt := List.idxOf_lt_length hx_mem
      rw [List.mem_iff_getElem]
      refine ⟨order.idxOf x - (order.idxOf 6 + 1), by simp; omega, ?_⟩
      simp [Nat.add_sub_cancel' hx]
  have h0_in : (0 : Fin 15) ∈ strip15 first len :=
    hstrip.mem_iff.mp ((hdrop_mem 0).mpr h6_0)
  have h7_in : (7 : Fin 15) ∈ strip15 first len :=
    hstrip.mem_iff.mp ((hdrop_mem 7).mpr (by omega))
  have h6_out : (6 : Fin 15) ∉ strip15 first len := by
    intro h6in
    exact Nat.lt_irrefl _ ((hdrop_mem 6).mp (hstrip.mem_iff.mpr h6in))
  have h14_out : (14 : Fin 15) ∉ strip15 first len := by
    intro h14in
    have := (hdrop_mem 14).mp (hstrip.mem_iff.mpr h14in)
    omega
  have hno_arc : ((List.range 15).all fun f =>
      (List.range 14).all fun l0 =>
        let l := l0 + 1
        !((0 : Fin 15) ∈ strip15 f l ∧ (7 : Fin 15) ∈ strip15 f l ∧
          (6 : Fin 15) ∉ strip15 f l ∧ (14 : Fin 15) ∉ strip15 f l)) = true := by
    decide +kernel
  have hbad := List.all_eq_true.mp
    (List.all_eq_true.mp hno_arc first (List.mem_range.mpr (by omega)))
    (len - 1) (List.mem_range.mpr (by omega))
  dsimp only at hbad
  rw [show len - 1 + 1 = len by omega] at hbad
  simp [h0_in, h7_in, h6_out, h14_out] at hbad

theorem ae_cuts_covered {order : List (Fin 15)}
    (h : CyclicEndRemoval (List.finRange 15) order)
    (h14_6 : order.idxOf 14 < order.idxOf 6)
    (h6_0 : order.idxOf 6 < order.idxOf 0)
    (h8_14 : order.idxOf 8 < order.idxOf 14)
    (h14_7 : order.idxOf 14 < order.idxOf 7)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k < 15)
    (h11k : let m25 := aeTo25Mask (maskOf15 (order.drop k))
      m25 ∈ (0 :: S27.EndpointOrder.exactMasks) ∨
        (whole11Mask ^^^ m25) ∈ (0 :: S27.EndpointOrder.exactMasks)) :
    canon15 (maskOf15 (order.drop k)) ∈ 0 :: canonical39Masks := by
  obtain ⟨first, len, hfirst, hlen1, hlen14, hstrip⟩ := cyclicEndRemoval_drop_strip15 h hk0 hk1
  rw [maskOf15_perm hstrip]
  have hnd_order : order.Nodup := h.perm.nodup_iff.mpr (List.nodup_finRange 15)
  have hnd_drop : (order.drop k).Nodup := hnd_order.sublist (List.drop_sublist _ _)
  have hnd_strip : (strip15 first len).Nodup := hnd_drop.perm hstrip
  have hm_eq : maskOf15 (order.drop k) = maskOf15 (strip15 first len) := maskOf15_perm hstrip
  have hdrop_mem : ∀ x : Fin 15, x ∈ order.drop k ↔ k ≤ order.idxOf x := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_drop]
      rw [List.idxOf_getElem hnd_order]
      omega
    · intro hx
      have hx_mem : x ∈ order := h.perm.mem_iff.mpr (by simp)
      have hx_lt := List.idxOf_lt_length hx_mem
      have hord_len : order.length = 15 := by simpa using h.perm.length_eq
      rw [List.mem_iff_getElem]
      refine ⟨order.idxOf x - k, by simp [hord_len]; omega, ?_⟩
      simp [Nat.add_sub_cancel' hx]
  have hne7 : ¬ (first = 7 ∧ len = 1) := by
    rintro ⟨rfl, rfl⟩
    have h7s : strip15 7 1 = [7] := rfl
    rw [h7s] at hstrip
    exact drop_ne_singleton_seven h h14_6 h6_0 hk0 hk1 hstrip
  have hS_not : ¬ ((maskOf15 (strip15 first len)).testBit (14 : Fin 15).val = false ∧
      (maskOf15 (strip15 first len)).testBit (8 : Fin 15).val = true) := by
    rw [maskOf15_testBit, maskOf15_testBit]
    intro ⟨h14, h8⟩
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h14 h8
    have h14' : ¬ k ≤ order.idxOf 14 := fun hc => h14 (hstrip.mem_iff.mp ((hdrop_mem 14).mpr hc))
    have h8' : k ≤ order.idxOf 8 := (hdrop_mem 8).mp (hstrip.mem_iff.mpr h8)
    omega
  have hC_not : ¬ ((maskOf15 (strip15 first len)).testBit (14 : Fin 15).val = true ∧
      (maskOf15 (strip15 first len)).testBit (7 : Fin 15).val = false) := by
    rw [maskOf15_testBit, maskOf15_testBit]
    intro ⟨h14, h7⟩
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h14 h7
    have h14' : k ≤ order.idxOf 14 := (hdrop_mem 14).mp (hstrip.mem_iff.mpr h14)
    have h7' : ¬ k ≤ order.idxOf 7 := fun hc => h7 (hstrip.mem_iff.mp ((hdrop_mem 7).mpr hc))
    omega
  dsimp only at h11k
  rw [hm_eq] at h11k
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp aeArcCheck_true first (List.mem_range.mpr hfirst))
    (len - 1) (List.mem_range.mpr (by omega))
  dsimp only at hcheck
  rw [show len - 1 + 1 = len by omega] at hcheck
  simp only [hne7, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  split_ifs at hcheck with hS hC h11c
  · exfalso; exact hS_not hS
  · exfalso; exact hC_not hC
  · exfalso; exact absurd h11k (of_decide_eq_false h11c)
  · exact of_decide_eq_true hcheck

theorem ae_cuts_covered_128 {order : List (Fin 15)}
    (h : CyclicEndRemoval (List.finRange 15) order)
    (h14_7 : order.idxOf 14 < order.idxOf 7)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k < 15)
    (hS_ok : k ≤ order.idxOf 14 ∨ order.idxOf 8 < k)
    (h11k : let m25 := aeTo25Mask (maskOf15 (order.drop k))
      m25 ∈ (0 :: S27.EndpointOrder.exactMasks) ∨
        (whole11Mask ^^^ m25) ∈ (0 :: S27.EndpointOrder.exactMasks)) :
    canon15 (maskOf15 (order.drop k)) ∈ 0 :: 128 :: canonical39Masks := by
  obtain ⟨first, len, hfirst, hlen1, hlen14, hstrip⟩ := cyclicEndRemoval_drop_strip15 h hk0 hk1
  rw [maskOf15_perm hstrip]
  have hnd_order : order.Nodup := h.perm.nodup_iff.mpr (List.nodup_finRange 15)
  have hnd_drop : (order.drop k).Nodup := hnd_order.sublist (List.drop_sublist _ _)
  have hnd_strip : (strip15 first len).Nodup := hnd_drop.perm hstrip
  have hm_eq : maskOf15 (order.drop k) = maskOf15 (strip15 first len) := maskOf15_perm hstrip
  have hord_len : order.length = 15 := by simpa using h.perm.length_eq
  have hdrop_mem : ∀ x : Fin 15, x ∈ order.drop k ↔ k ≤ order.idxOf x := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.getElem_drop]
      rw [List.idxOf_getElem hnd_order]
      omega
    · intro hx
      have hx_mem : x ∈ order := h.perm.mem_iff.mpr (by simp)
      have hx_lt := List.idxOf_lt_length hx_mem
      rw [List.mem_iff_getElem]
      refine ⟨order.idxOf x - k, by simp [hord_len]; omega, ?_⟩
      simp [Nat.add_sub_cancel' hx]
  have hS_not : ¬ ((maskOf15 (strip15 first len)).testBit (14 : Fin 15).val = false ∧
      (maskOf15 (strip15 first len)).testBit (8 : Fin 15).val = true) := by
    rw [maskOf15_testBit, maskOf15_testBit]
    intro ⟨h14, h8⟩
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h14 h8
    have h14' : ¬ k ≤ order.idxOf 14 := fun hc => h14 (hstrip.mem_iff.mp ((hdrop_mem 14).mpr hc))
    have h8' : k ≤ order.idxOf 8 := (hdrop_mem 8).mp (hstrip.mem_iff.mpr h8)
    rcases hS_ok with h14le | h8lt <;> omega
  have hC_not : ¬ ((maskOf15 (strip15 first len)).testBit (14 : Fin 15).val = true ∧
      (maskOf15 (strip15 first len)).testBit (7 : Fin 15).val = false) := by
    rw [maskOf15_testBit, maskOf15_testBit]
    intro ⟨h14, h7⟩
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h14 h7
    have h14' : k ≤ order.idxOf 14 := (hdrop_mem 14).mp (hstrip.mem_iff.mpr h14)
    have h7' : ¬ k ≤ order.idxOf 7 := fun hc => h7 (hstrip.mem_iff.mp ((hdrop_mem 7).mpr hc))
    omega
  dsimp only at h11k
  rw [hm_eq] at h11k
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp aeArcCheck128_true first (List.mem_range.mpr hfirst))
    (len - 1) (List.mem_range.mpr (by omega))
  dsimp only at hcheck
  rw [show len - 1 + 1 = len by omega] at hcheck
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  split_ifs at hcheck with hS hC h11c
  · exfalso; exact hS_not hS
  · exfalso; exact hC_not hC
  · exfalso; exact absurd h11k (of_decide_eq_false h11c)
  · exact of_decide_eq_true hcheck

lemma exactMasks_sub_whole11 :
    ∀ m ∈ (0 :: S27.EndpointOrder.exactMasks), m &&& whole11Mask = m := by
  have h : (0 :: S27.EndpointOrder.exactMasks).all (fun m => decide (m &&& whole11Mask = m)) = true := by
    decide +kernel
  exact fun m hm => of_decide_eq_true (List.all_eq_true.mp h m hm)

lemma aeSource_eq_mul (z σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) (i : Fin 15) :
    aeSource z σ n w i = aeSource z σ 1 w i * n := by
  fin_cases i <;>
    (dsimp only [aeSource]; apply Complex.ext <;>
      simp [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring)

theorem norm_aePrefixForce_eq (z σ : ℝ) {n : ℂ} (hn : ‖n‖ = 1) (w : Fin 5 → ℝ) (mask : ℕ) :
    ‖aePrefixForce z σ n w mask‖ = ‖aePrefixForce z σ 1 w mask‖ := by
  have h : aePrefixForce z σ n w mask = aePrefixForce z σ 1 w mask * n := by
    unfold aePrefixForce
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact aeSource_eq_mul z σ n w i
    · simp
  rw [h, norm_mul, hn, mul_one]

theorem norm_aePrefixForce_canon15 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (σ : ℝ) (w : Fin 5 → ℝ)
    (mask : ℕ) :
    ‖aePrefixForce z σ 1 w mask‖ = ‖aePrefixForce z σ 1 w (canon15 mask)‖ := by
  unfold canon15
  rcases le_total mask (32767 ^^^ mask) with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle]
    have hsum : aePrefixForce z σ 1 w mask + aePrefixForce z σ 1 w (32767 ^^^ mask) = 0 := by
      unfold aePrefixForce
      rw [← Finset.sum_add_distrib]
      trans (∑ i : Fin 15, aeSource z σ 1 w i)
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < 15 := i.isLt
        have h32 : (32767 : ℕ).testBit i.val = true := by
          have : ∀ j < 15, (32767 : ℕ).testBit j = true := by decide
          exact this i.val hi
        have hxor : (32767 ^^^ mask).testBit i.val = !(mask.testBit i.val) := by
          rw [Nat.testBit_xor, h32, Bool.true_xor]
        rw [hxor]
        cases mask.testBit i.val <;> simp
      · exact ae_force_balance hz σ 1 w
    have hneg : aePrefixForce z σ 1 w (32767 ^^^ mask) = -aePrefixForce z σ 1 w mask :=
      eq_neg_of_add_eq_zero_right hsum
    rw [hneg, norm_neg]

theorem norm_aePrefixForce_128 (z σ : ℝ) (w : Fin 5 → ℝ) :
    ‖aePrefixForce z σ 1 w 128‖ = |w 4| := by
  have hsum : aePrefixForce z σ 1 w 128 = w 4 • cis (Real.pi + σ) := by
    unfold aePrefixForce
    rw [Finset.sum_eq_single (7 : Fin 15)]
    · have hb : (128 : ℕ).testBit (7 : Fin 15).val = true := by decide
      simp [hb, aeSource]
    · intro i _ hi
      have hb : (128 : ℕ).testBit i.val = false := by
        have : ∀ j : Fin 15, j ≠ 7 → (128 : ℕ).testBit j.val = false := by decide
        exact this i hi
      simp [hb]
    · intro h7; exact (h7 (Finset.mem_univ _)).elim
  rw [hsum, norm_smul, Real.norm_eq_abs, norm_cis, mul_one]

end Bellman.SO2.S26
