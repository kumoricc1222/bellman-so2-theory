import Bellman.SO2.S26.WeightEvent

/-!
# Below-30° finite gate & calibration certificate checker on `[zEvent, 121/500]`

Extends `Below30Gate` down to `zEvent`:
- `theta_bounds_fifth` and `below30_contacts_chronological_fifth` on `[1/5, 1/4]`;
- analytic `mask163840_norm_le` via `1 - z * lam2 * (2 * eta - lam2)`;
- `mask809_norm_le'` and `mask3309568_norm_le'` using cell-certified `residual ≤ 0`;
- `ToEventRow` + `s26_to_event_certificate` (with `lam2` clipped to `[max 0 l2B.lo, l2B.hi]`
  using `WeightEvent.lam2_nonneg_above`).
-/

namespace Bellman.SO2.S26

open Set ComplexInterval
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped ENNReal Bellman.SO2.S28

private theorem theta_bounds_fifth {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    Real.pi / 12 < S28.theta z ∧ S28.theta z ≤ Real.pi / 6 := by
  have hb0 : 0 ≤ legB z := Real.sqrt_nonneg _
  have hb_lo : (44 / 100 : ℝ) < legB z := by
    have h : (44 / 100 : ℝ) ^ 2 < legB z ^ 2 := by
      rw [legB_sq (by linarith only [hz0])]
      norm_num
      linarith only [hz0]
    nlinarith only [hb0, h]
  have hb_hi : legB z ≤ 1 / 2 := by
    have h : legB z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [legB_sq (by linarith only [hz0])]
      linarith only [hz1]
    nlinarith only [hb0, h]
  have hs6 : Real.sqrt 6 ≤ 5 / 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
  have hs2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  have hsin12 : Real.sin (Real.pi / 12) < legB z := by
    have hs : Real.sin (Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
      have h23 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.sin_sub,
        Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
      linear_combination h23 / 4
    linarith only [hs, hs6, hs2, hb_lo]
  have hlo : Real.pi / 12 < Real.arcsin (legB z) := by
    rw [← Real.arcsin_sin (by linarith only [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 12)
      (by linarith only [Real.pi_pos] : Real.pi / 12 ≤ Real.pi / 2)]
    exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin12 (by linarith only [hb_hi])
  have hhi : Real.arcsin (legB z) ≤ Real.pi / 6 := by
    rw [← Real.arcsin_sin (by linarith only [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
      (by linarith only [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2), Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin hb_hi
  exact ⟨hlo, hhi⟩

private theorem below30_alphabet_sorted_fifth {θ : ℝ} (h1 : Real.pi / 12 < θ) (h2 : θ ≤ Real.pi / 6) :
    S27.FiniteGateFirstCell.alphabet19.Pairwise
      (fun i j => S27.labelAngle θ q0 q0 i < S27.labelAngle θ q0 q0 j) := by
  simp [S27.FiniteGateFirstCell.alphabet19, S27.labelAngle, q0, List.pairwise_cons]
  repeat' (first | apply And.intro | linarith only [h1, h2, Real.pi_pos])

private theorem rel_mem_left {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) (a : α) (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => simp at ha
  | @cons x y xs ys hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hrel⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem y hb, hrel⟩

private theorem blocks_sorted {order : List (Fin 25)} {bs : List (List (Fin 25))}
    (pt : Fin 25 → ℕ) (ht : order.Pairwise (fun i j => pt i ≤ pt j))
    (hb : List.Forall₂ (fun ms i => ∀ j ∈ ms, pt j = pt i) bs order) :
    bs.flatten.Pairwise (fun i j => pt i ≤ pt j) := by
  induction hb with
  | nil => simp
  | @cons ms i bs order he hb ih =>
    rw [List.pairwise_cons] at ht
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨List.pairwise_iff_getElem.mpr (fun j k hj hk _ => by
      rw [he _ (List.getElem_mem hj), he _ (List.getElem_mem hk)]), ih ht.2, ?_⟩
    intro a ha b hb'
    obtain ⟨grp, hgrp, hbGrp⟩ := List.mem_flatten.mp hb'
    obtain ⟨r, hr, heq⟩ := rel_mem_left hb grp hgrp
    rw [he a ha, heq b hbGrp]
    exact ht.1 r hr

private theorem collapse_angle_q0 (θ : ℝ) (i : Fin 25) :
    S27.labelAngle θ q0 q0 (S27.collapse i) = S27.labelAngle θ q0 q0 i := by
  fin_cases i <;> rfl

private theorem collapse_twice (i : Fin 25) : S27.collapse (S27.collapse i) = S27.collapse i := by
  fin_cases i <;> rfl

private theorem collapse_fixed (i : Fin 25) (h : i ∈ S27.FiniteGateFirstCell.alphabet19) :
    S27.collapse i = i := by
  fin_cases i <;> first | rfl | exact False.elim ((by decide : ¬ _ ∈ S27.FiniteGateFirstCell.alphabet19) h)

private theorem blocks_flat :
    S27.FiniteGateFirstCell.alphabet19.flatMap S27.collapsedBlock = List.finRange 25 := by
  decide +kernel

theorem below30_contacts_chronological_fifth {xs : List ℂ} (A : S28.Anchors xs)
    {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)),
      S27.AtomicContacts z (l0 z) q0 (cis A.angle) {x | x ∈ xs} pt ∧
      (∀ i, pt i ∈ xs) ∧
      CyclicEndRemoval (List.finRange 25) order ∧
      pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧ pt 0 = xs.get A.last ∧
      order.idxOf 24 < order.idxOf 12 ∧ order.idxOf 12 < order.idxOf 0 ∧
      order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) := by
  classical
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hz0], by linarith only [hz1]⟩
  have hθ := theta_bounds_fifth hz0 hz1
  have hpq : S27.entryAngle z (l0 z) = q0 := by
    unfold S27.entryAngle l0 S28.theta; ring
  let α := S27.labelAngle (S28.theta z) q0 q0
  let ang (i : Fin 25) := A.angle + α i
  haveI : Nonempty (Fin xs.length) := ⟨A.first⟩
  have hex (i : Fin 25) := exists_maxAt (m := xs.length) xs.get (cis (ang i))
  choose other hOther using hex
  let idx (i : Fin 25) := if i = 24 then A.first else if i = 12 then A.middle else
    if i = 0 then A.last else other i
  have a0 : ang 0 = A.angle := by change A.angle + 0 = _; rw [add_zero]
  have a12 : ang 12 = A.angle + Real.pi := rfl
  have a24 : ang 24 = A.angle + 2 * Real.pi := rfl
  have i0 : idx 0 = A.last := by simp [idx]
  have i12 : idx 12 = A.middle := by simp [idx]
  have i24 : idx 24 = A.first := by simp [idx]
  have hidx (i : Fin 25) : MaxAt xs.get (cis (ang i)) (idx i) := by
    by_cases hi : i = 24
    · rw [hi, i24, a24, cis_periodic]; exact A.first_max
    · by_cases hj : i = 12
      · rw [hj, i12, a12, cis_add_pi]; exact A.middle_max
      · by_cases hk : i = 0
        · rw [hk, i0, a0]; exact A.last_max
        · simpa only [idx, hi, hj, hk, if_false] using hOther i
  let pt (i : Fin 25) := xs.get (idx (S27.collapse i))
  have hpt0 : pt 0 = xs.get A.last := congrArg xs.get i0
  have hpt12 : pt 12 = xs.get A.middle := congrArg xs.get i12
  have hpt24 : pt 24 = xs.get A.first := congrArg xs.get i24
  have hp (i : Fin 25) : pt i ∈ xs := List.get_mem _ _
  have hs (i : Fin 25) : SupportsOn {x | x ∈ xs} (cis (ang i)) (pt i) := by
    intro y hy
    obtain ⟨j, rfl⟩ := List.get_of_mem hy
    have h : ang (S27.collapse i) = ang i := by simp [ang, α, collapse_angle_q0]
    rw [← h]
    exact hidx (S27.collapse i) j
  have hEq (i : Fin 25) : dot (cis (ang i)) (pt i) = support {x | x ∈ xs} (cis (ang i)) :=
    (dot_le_support (List.finite_toSet _).isCompact (hp i) _).antisymm (support_le ⟨pt i, hp i⟩ (hs i))
  have hcontact : S27.AtomicContacts z (l0 z) q0 (cis A.angle) {x | x ∈ xs} pt := by
    constructor
    · intro f i
      rw [S27.direction_agrees_with_label hz, hpq, mul_comm, ← cis_add]
      exact hEq (S27.labelOf f i)
    · have hF := hEq 24
      have hT := hEq 0
      rw [a24, cis_periodic] at hF
      rw [a0] at hT
      exact hF.trans hT.symm
  let inner : List (Fin 25) := [2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23]
  have hLbl : (0 : Fin 25) :: (inner ++ [24]) = S27.FiniteGateFirstCell.alphabet19 := by
    decide +kernel
  have hsort : S27.FiniteGateFirstCell.alphabet19.Pairwise (fun i j => ang i < ang j) := by
    apply List.Pairwise.imp _ (below30_alphabet_sorted_fifth hθ.1 hθ.2)
    intro i j h
    simpa only [ang, α] using add_lt_add_left h A.angle
  obtain ⟨small, hcy, bs, ho, hbs⟩ := cyclic_weak_marked_traversal
    (first := (0 : Fin 25)) (last := 24) (inner := inner)
    hn he hmin pt ang a0 a24 (fun i _ => ⟨hp i, hs i⟩)
    (by rw [hLbl]; exact hsort) (by rw [hpt24, hpt0]; exact A.tangential_lt)
  rw [hLbl] at hcy hbs
  have hbs' : List.Forall₂ (fun ms x => ∀ i ∈ ms, pt i = x)
      bs (xs.filter (fun x => decide (∃ i ∈ S27.FiniteGateFirstCell.alphabet19, pt i = x))) := by
    apply hbs.imp
    intro ms x h i hi
    exact of_decide_eq_true (List.mem_filter.mp (h.mem_iff.mp hi)).2
  obtain ⟨time, _, ht, htime, _⟩ :=
    chronological_mark_times pt hp hn List.filter_sublist hbs' ho
  have hsOrder : small.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) := by
    apply htime.imp
    intro i j hij
    rwa [← ht i, ← ht j]
  have hm (i : Fin 25) (hi : i ∈ small) : i ∈ S27.FiniteGateFirstCell.alphabet19 :=
    hcy.perm.mem_iff.mp hi
  obtain ⟨large, hlg, hfull⟩ := hcy.expand_blocks S27.collapsedBlock (fun i hi hnil => by
    have hh : i ∈ S27.collapsedBlock i :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (collapse_fixed i (hm i hi))⟩
    simp [hnil] at hh)
  rw [blocks_flat] at hfull
  have hlg' : List.Forall₂ (fun ms i => ∀ j ∈ ms, xs.idxOf (pt j) = xs.idxOf (pt i)) large small := by
    apply hlg.imp
    intro ms i hperm j hj
    have hji : S27.collapse j = i :=
      of_decide_eq_true (List.mem_filter.mp (hperm.mem_iff.mp hj)).2
    have hfix : S27.collapse i = i := by rw [← hji, collapse_twice]
    simp only [pt, hji, hfix]
  have hsOrder' := blocks_sorted (fun i => xs.idxOf (pt i)) hsOrder hlg'
  have hw (i : Fin 25) : i ∈ large.flatten := hfull.perm.mem_iff.mpr (List.mem_finRange i)
  refine ⟨pt, large.flatten, hcontact, hp, hfull, hpt24, hpt12, hpt0,
    idxOf_lt_of_mark_time_lt hsOrder' (hw 24) (hw 12) ?_,
    idxOf_lt_of_mark_time_lt hsOrder' (hw 12) (hw 0) ?_, hsOrder'⟩
  · rw [hpt24, hpt12]
    simpa only [List.get_eq_getElem, List.idxOf_getElem hn] using A.first_lt_middle
  · rw [hpt12, hpt0]
    simpa only [List.get_eq_getElem, List.idxOf_getElem hn] using A.middle_lt_last

/-! ### Analytic mask `163840` and cell-certified masks `809`, `3309568` -/

private lemma mask163840_labels : S27.maskLabels 163840 = [15, 17] := by decide +kernel
private lemma mask809_labels' : S27.maskLabels 809 = [0, 3, 5, 8, 9] := by decide +kernel
private lemma mask3309568_labels' : S27.maskLabels 3309568 = [15, 17, 20, 21] := by decide +kernel

private lemma fl_0 (z : ℝ) : frameLoad z 0 =
    ⟨legB z * (lam1 z (yRoot z) + legA z * nu z (yRoot z) - eta z (yRoot z)),
      legA z * (lam1 z (yRoot z) + legA z * nu z (yRoot z) - eta z (yRoot z))⟩ := by simp [frameLoad]
private lemma fl_3 (z : ℝ) : frameLoad z 3 = ⟨0, legA z * lam2 z (yRoot z)⟩ := by simp [frameLoad]
private lemma fl_5 (z : ℝ) : frameLoad z 5 =
    ⟨-(legA z * legB z * nu z (yRoot z)), z * nu z (yRoot z)⟩ := by simp [frameLoad]
private lemma fl_8 (z : ℝ) : frameLoad z 8 = ⟨-(legB z * lam1 z (yRoot z)), 0⟩ := by simp [frameLoad]
private lemma fl_9 (z : ℝ) : frameLoad z 9 =
    ⟨-(2 * legA z * legB z * nu z (yRoot z)), nu z (yRoot z) * (2 * z - 1)⟩ := by simp [frameLoad]
private lemma fl_15 (z : ℝ) : frameLoad z 15 = ⟨0, -(legA z * lam1 z (yRoot z))⟩ := by simp [frameLoad]
private lemma fl_17 (z : ℝ) : frameLoad z 17 =
    ⟨legA z * legB z * nu z (yRoot z), -(z * nu z (yRoot z))⟩ := by simp [frameLoad]
private lemma fl_20 (z : ℝ) : frameLoad z 20 = ⟨legB z * lam2 z (yRoot z), 0⟩ := by simp [frameLoad]
private lemma fl_21 (z : ℝ) : frameLoad z 21 =
    ⟨2 * legA z * legB z * nu z (yRoot z), nu z (yRoot z) * (1 - 2 * z)⟩ := by simp [frameLoad]

private lemma mask163840_norm_sq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    ‖normal (legA z) (legB z) *
      S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 163840‖ ^ 2 =
      1 - z * lam2 z (yRoot z) * (2 * eta z (yRoot z) - lam2 z (yRoot z)) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  rw [frame_force_of_mask, mask163840_labels]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 15, frameLoad_eq hz0 hz1 17, fl_15, fl_17]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 : legA z ^ 2 = 1 - z := legA_sq hzle
  have hb2 : legB z ^ 2 = z := legB_sq hz0.le
  have hA2 : A0 z (yRoot z) ^ 2 = z * yRoot z ^ 2 + d z ^ 2 := A0_sq hz0.le (yRoot z)
  have hsum : (⟨0, -(legA z * lam1 z (yRoot z))⟩ : ℂ) +
      ⟨legA z * legB z * nu z (yRoot z), -(z * nu z (yRoot z))⟩ =
      ⟨legA z * legB z * nu z (yRoot z),
       -(legB z * (legA z * yRoot z + d z) / A0 z (yRoot z))⟩ := by
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, lam1]
      field_simp [ha0.ne', hA0.ne']
      ring
  rw [hsum, Complex.sq_norm, Complex.normSq_apply]
  have hpyth : (legA z * d z - z * yRoot z) ^ 2 + z * (legA z * yRoot z + d z) ^ 2 =
      A0 z (yRoot z) ^ 2 := by
    calc (legA z * d z - z * yRoot z) ^ 2 + z * (legA z * yRoot z + d z) ^ 2
        = (legA z ^ 2 + z) * (z * yRoot z ^ 2 + d z ^ 2) := by ring
      _ = 1 * A0 z (yRoot z) ^ 2 := by rw [show legA z ^ 2 + z = 1 by linarith only [ha2], hA2]
      _ = A0 z (yRoot z) ^ 2 := one_mul _
  have h1 : (-(legB z * (legA z * yRoot z + d z) / A0 z (yRoot z))) *
      (-(legB z * (legA z * yRoot z + d z) / A0 z (yRoot z))) =
      1 - z * eta z (yRoot z) ^ 2 := by
    unfold eta
    field_simp [hb0.ne', hA0.ne']
    have hb4 : legB z ^ 4 = z ^ 2 := by
      rw [show legB z ^ 4 = (legB z ^ 2) ^ 2 by ring, hb2]
    ring_nf
    rw [hb2, hb4]
    linear_combination z * A0 z (yRoot z) ^ 2 * hpyth
  have h2 : (legA z * legB z * nu z (yRoot z)) * (legA z * legB z * nu z (yRoot z)) =
      z * (eta z (yRoot z) - lam2 z (yRoot z)) ^ 2 := by
    have hnu : legA z * nu z (yRoot z) = eta z (yRoot z) - lam2 z (yRoot z) := by
      unfold lam2; ring
    calc (legA z * legB z * nu z (yRoot z)) * (legA z * legB z * nu z (yRoot z))
        = legB z ^ 2 * (legA z * nu z (yRoot z)) ^ 2 := by ring
      _ = z * (eta z (yRoot z) - lam2 z (yRoot z)) ^ 2 := by rw [hb2, hnu]
  rw [h2, h1]
  ring

theorem mask163840_norm_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (hl2 : 0 ≤ lam2 z (yRoot z)) (h2e : 0 ≤ 2 * eta z (yRoot z) - lam2 z (yRoot z))
    (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 163840‖ ≤ 1 := by
  have hsq : ‖normal (legA z) (legB z) *
      S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 163840‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, mask163840_norm_sq hz0 hz1]
    have hprod : 0 ≤ z * lam2 z (yRoot z) * (2 * eta z (yRoot z) - lam2 z (yRoot z)) :=
      mul_nonneg (mul_nonneg hz0.le hl2) h2e
    linarith only [hprod]
  exact norm_prefixForce_of_frame hz0 hz1 l q hn 163840 hsq rfl

private lemma mask809_frame' {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    normal (legA z) (legB z) * S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 809 =
      uVec z (yRoot z) - nu z (yRoot z) • n0Vec z := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  rw [frame_force_of_mask, mask809_labels']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 0, frameLoad_eq hz0 hz1 3, frameLoad_eq hz0 hz1 5,
    frameLoad_eq hz0 hz1 8, frameLoad_eq hz0 hz1 9, fl_0, fl_3, fl_5, fl_8, fl_9]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, n0Vec, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

private lemma mask809_norm_le' {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (heta : 0 ≤ eta z (yRoot z)) (hres : residual z (yRoot z) ≤ 0)
    (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 809‖ ≤ 1 := by
  have hsq : ‖uVec z (yRoot z) - nu z (yRoot z) • n0Vec z‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, norm_sq_u_sub_nu_n0 hz0 hz1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos heta hres]
  exact norm_prefixForce_of_frame hz0 hz1 l q hn 809 hsq (mask809_frame' hz0 hz1)

private lemma mask3309568_norm_le' {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (heta : 0 ≤ eta z (yRoot z)) (hres : residual z (yRoot z) ≤ 0)
    (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 3309568‖ ≤ 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hsq : ‖-(uVec z (yRoot z) - nu z (yRoot z) • n0Vec z)‖ ≤ 1 := by
    rw [norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, norm_sq_u_sub_nu_n0 hz0 hz1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos heta hres]
  refine norm_prefixForce_of_frame hz0 hz1 l q hn 3309568 hsq ?_
  rw [frame_force_of_mask, mask3309568_labels']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 15, frameLoad_eq hz0 hz1 17, frameLoad_eq hz0 hz1 20,
    frameLoad_eq hz0 hz1 21, fl_15, fl_17, fl_20, fl_21]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, n0Vec, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

/-! ### `ToEventRow` checker & `s26_to_event_certificate` -/

def residualExpr : Expression :=
  Expression.add
    (Expression.div
      (Expression.add
        (Expression.mul (Expression.const 3) (Expression.mul S27.zExpr yExpr))
        (Expression.mul S27.aExpr s26dExpr))
      (Expression.mul S27.bExpr A0Expr))
    (Expression.div
      (Expression.mul (Expression.const 2)
        (Expression.mul S27.aExpr (Expression.sub (Expression.mul S27.aExpr yExpr) s26kExpr)))
      (Expression.mul S27.bExpr B0Expr))

private lemma aExpr_val'' (z y : ℝ) : S27.aExpr.value z y = legA z := by
  change (Expression.sqrt (Expression.sub (Expression.const 1) S27.zExpr)).value z y = legA z
  simp [S27.zExpr, Expression.value, legA]
private lemma bExpr_val'' (z y : ℝ) : S27.bExpr.value z y = legB z := by
  simp [S27.bExpr, S27.zExpr, Expression.value, legB]
private lemma dExpr_val'' (z y : ℝ) : s26dExpr.value z y = d z := by
  simp [s26dExpr, Expression.value, d, aExpr_val'']
private lemma kExpr_val'' (z y : ℝ) : s26kExpr.value z y = k z := by
  simp [s26kExpr, Expression.value, k, aExpr_val'']
private lemma akExpr_val'' (z y : ℝ) : akExpr.value z y = legA z * k z := by
  simp [akExpr, Expression.value, aExpr_val'', kExpr_val'']
private lemma A0Expr_val'' (z y : ℝ) : A0Expr.value z y = A0 z y := by
  simp [A0Expr, Expression.value, S27.zExpr, yExpr, A0, dExpr_val'']; ring_nf
private lemma B0Expr_val'' (z y : ℝ) : B0Expr.value z y = B0 z y := by
  simp [B0Expr, Expression.value, S27.zExpr, yExpr, B0, akExpr_val'', kExpr_val'']; ring_nf
private lemma nuExpr_val'' (z y : ℝ) : nuExpr.value z y = nu z y := by
  simp [nuExpr, Expression.value, yExpr, A0Expr_val'', B0Expr_val'', aExpr_val'', bExpr_val'', dExpr_val'', kExpr_val'', nu]
private lemma etaExpr_val'' (z y : ℝ) : etaExpr.value z y = eta z y := by
  simp [etaExpr, Expression.value, S27.zExpr, yExpr, A0Expr_val'', aExpr_val'', bExpr_val'', dExpr_val'', eta]
private lemma lam2Expr_val'' (z y : ℝ) : lam2Expr.value z y = lam2 z y := by
  simp [lam2Expr, Expression.value, etaExpr_val'', nuExpr_val'', aExpr_val'', lam2]
private lemma lam1Expr_val'' (z y : ℝ) : lam1Expr.value z y = lam1 z y := by
  simp [lam1Expr, Expression.value, S27.zExpr, yExpr, A0Expr_val'', nuExpr_val'', aExpr_val'', bExpr_val'', dExpr_val'', lam1]
private lemma totalLenExpr_val'' (z y : ℝ) : totalLenExpr.value z y = 2 * A0 z y + B0 z y := by
  simp [totalLenExpr, Expression.value, A0Expr_val'', B0Expr_val'']
private lemma massExpr_val'' (z : ℝ) : massExpr.value z (yRoot z) = s26Mass z := by
  simp [massExpr, Expression.value, totalLenExpr_val'', aExpr_val'', bExpr_val'', s26Mass, totalLength]
private lemma residualExpr_val'' (z y : ℝ) : residualExpr.value z y = residual z y := by
  simp [residualExpr, Expression.value, S27.zExpr, yExpr, A0Expr_val'', B0Expr_val'',
    aExpr_val'', bExpr_val'', dExpr_val'', kExpr_val'', residual]
  ring

def strict16Masks : List ℕ := strict17Masks.filter (· != 163840)

private lemma exactMasks_partition16 :
    (0 :: S27.EndpointOrder.exactMasks).all (fun m =>
      decide (m = 0 ∨ m ∈ [297, 4905, 1212416, 809, 3309568, 163840] ∨ m ∈ strict16Masks)) = true := by
  decide +kernel

private def zeroCBox : ComplexInterval := ComplexInterval.ofReal (GridInterval.point 0)

private lemma frameLoadBox_sound' {z : ℝ}
    {aB bB zB l1B l2B nvB evB : GridInterval}
    (ha : aB.Contains (legA z)) (hb : bB.Contains (legB z)) (hz : zB.Contains z)
    (hl1 : l1B.Contains (lam1 z (yRoot z))) (hl2 : l2B.Contains (lam2 z (yRoot z)))
    (hnv : nvB.Contains (nu z (yRoot z))) (hev : evB.Contains (eta z (yRoot z)))
    (j : Fin 25) :
    (frameLoadBox aB bB zB l1B l2B nvB evB j).Contains (frameLoad z j) := by
  have h0 : (GridInterval.point 0).Contains (0 : ℝ) := by
    simpa only [Rat.cast_zero] using GridInterval.point_sound 0
  have h1 : (GridInterval.point 1).Contains (1 : ℝ) := by
    simpa only [Rat.cast_one] using GridInterval.point_sound 1
  have h2 : (GridInterval.point 2).Contains (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using GridInterval.point_sound 2
  have hz0 : zeroCBox.Contains (0 : ℂ) := ComplexInterval.ofReal_sound h0
  rcases eq_or_ne j 0 with rfl | h0'
  · simp only [frameLoadBox, frameLoad, ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb (GridInterval.sub_sound (GridInterval.add_sound hl1 (GridInterval.mul_sound ha hnv)) hev),
      GridInterval.mul_sound ha (GridInterval.sub_sound (GridInterval.add_sound hl1 (GridInterval.mul_sound ha hnv)) hev)⟩
  rcases eq_or_ne j 3 with rfl | h3'
  · simp only [frameLoadBox, frameLoad, h0', ↓reduceIte]
    exact ⟨h0, GridInterval.mul_sound ha hl2⟩
  rcases eq_or_ne j 5 with rfl | h5'
  · simp only [frameLoadBox, frameLoad, h0', h3', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound (GridInterval.mul_sound ha hb) hnv), GridInterval.mul_sound hz hnv⟩
  rcases eq_or_ne j 8 with rfl | h8'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound hb hl1), h0⟩
  rcases eq_or_ne j 9 with rfl | h9'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound (GridInterval.mul_sound (GridInterval.mul_sound h2 ha) hb) hnv),
      GridInterval.mul_sound hnv (GridInterval.sub_sound (GridInterval.mul_sound h2 hz) h1)⟩
  rcases eq_or_ne j 12 with rfl | h12'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', ↓reduceIte]
    exact ⟨GridInterval.neg_sound (GridInterval.mul_sound hb (GridInterval.add_sound hl2 (GridInterval.mul_sound ha hnv))),
      GridInterval.neg_sound (GridInterval.mul_sound ha (GridInterval.add_sound hl2 (GridInterval.mul_sound ha hnv)))⟩
  rcases eq_or_ne j 15 with rfl | h15'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', ↓reduceIte]
    exact ⟨h0, GridInterval.neg_sound (GridInterval.mul_sound ha hl1)⟩
  rcases eq_or_ne j 17 with rfl | h17'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', ↓reduceIte]
    exact ⟨GridInterval.mul_sound (GridInterval.mul_sound ha hb) hnv, GridInterval.neg_sound (GridInterval.mul_sound hz hnv)⟩
  rcases eq_or_ne j 20 with rfl | h20'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb hl2, h0⟩
  rcases eq_or_ne j 21 with rfl | h21'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', ↓reduceIte]
    exact ⟨GridInterval.mul_sound (GridInterval.mul_sound (GridInterval.mul_sound h2 ha) hb) hnv,
      GridInterval.mul_sound hnv (GridInterval.sub_sound h1 (GridInterval.mul_sound h2 hz))⟩
  rcases eq_or_ne j 24 with rfl | h24'
  · simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', h21', ↓reduceIte]
    exact ⟨GridInterval.mul_sound hb hev, GridInterval.mul_sound ha hev⟩
  simp only [frameLoadBox, frameLoad, h0', h3', h5', h8', h9', h12', h15', h17', h20', h21', h24', ↓reduceIte]
  exact hz0

def toEventCalibData (Z Y : RationalInterval) :
    Option (GridInterval × GridInterval × GridInterval × GridInterval) := do
  let X := GridInterval.round Z
  let U := GridInterval.round Y
  let aB ← gridBounds X U S27.aExpr
  let bB ← gridBounds X U S27.bExpr
  let nvB ← gridBounds X U nuExpr
  let evB ← gridBounds X U etaExpr
  let l2B ← gridBounds X U lam2Expr
  let l1B ← gridBounds X U lam1Expr
  let resB ← gridBounds X U residualExpr
  let l2B' : GridInterval := ⟨max 0 l2B.lo, l2B.hi⟩
  let twoEtaMinusL2 := (evB.add evB).sub l2B'
  if !(decide (0 ≤ l1B.lo ∧ l2B'.lo ≤ l2B'.hi ∧ 0 ≤ nvB.lo ∧ 0 ≤ evB.lo ∧
      resB.hi ≤ 0 ∧ 0 ≤ twoEtaMinusL2.lo)) then none
  else
    let ok16 := strict16Masks.all fun mask =>
      S27.unitBox (S27.sumBoxes
        ((S27.maskLabels mask).map (frameLoadBox aB bB X l1B l2B' nvB evB)))
    if !ok16 then none
    else some (l1B, l2B', nvB, evB)

private lemma toEventCalibData_sound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (hl2nn : 0 ≤ lam2 z (yRoot z))
    {Z Y : RationalInterval} (hZ : Z.Contains z) (hY : Y.Contains (yRoot z))
    {l1B l2B' nvB evB : GridInterval}
    (hc : toEventCalibData Z Y = some (l1B, l2B', nvB, evB)) :
    (∀ f, 0 ≤ wCalib z f) ∧ 0 ≤ eta z (yRoot z) ∧
      0 ≤ 2 * eta z (yRoot z) - lam2 z (yRoot z) ∧
      residual z (yRoot z) ≤ 0 ∧
      ∀ mask ∈ strict16Masks, ∀ l q : ℝ, ∀ n : ℂ, ‖n‖ = 1 →
        ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
  unfold toEventCalibData at hc
  set X := GridInterval.round Z
  set U := GridInterval.round Y
  cases haB : gridBounds X U S27.aExpr <;>
    cases hbB : gridBounds X U S27.bExpr <;>
    cases hnvB : gridBounds X U nuExpr <;>
    cases hevB : gridBounds X U etaExpr <;>
    cases hl2B : gridBounds X U lam2Expr <;>
    cases hl1B : gridBounds X U lam1Expr <;>
    cases hresB : gridBounds X U residualExpr <;>
    simp only [haB, hbB, hnvB, hevB, hl2B, hl1B, hresB, bind, Option.bind, reduceCtorEq] at hc
  rename_i aB bB nvB evB l2B l1B resB
  split at hc
  · contradiction
  · rename_i hpos
    have hpos' : 0 ≤ l1B.lo ∧ max 0 l2B.lo ≤ l2B.hi ∧ 0 ≤ nvB.lo ∧ 0 ≤ evB.lo ∧
        resB.hi ≤ 0 ∧ 0 ≤ ((evB.add evB).sub ⟨max 0 l2B.lo, l2B.hi⟩).lo := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] using hpos
    split at hc
    · contradiction
    · rename_i h16
      have h16' : strict16Masks.all (fun mask => S27.unitBox (S27.sumBoxes
          ((S27.maskLabels mask).map (frameLoadBox aB bB X l1B ⟨max 0 l2B.lo, l2B.hi⟩ nvB evB)))) = true := by
        simpa only [Bool.not_eq_true', Bool.not_eq_false] using h16
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      have hX := GridInterval.round_sound hZ
      have hU := GridInterval.round_sound hY
      have ha : aB.Contains (legA z) := by simpa [aExpr_val''] using grid_sound hX hU S27.aExpr haB
      have hb : bB.Contains (legB z) := by simpa [bExpr_val''] using grid_sound hX hU S27.bExpr hbB
      have hnv : nvB.Contains (nu z (yRoot z)) := by simpa [nuExpr_val''] using grid_sound hX hU nuExpr hnvB
      have hev : evB.Contains (eta z (yRoot z)) := by simpa [etaExpr_val''] using grid_sound hX hU etaExpr hevB
      have hl2_raw : l2B.Contains (lam2 z (yRoot z)) := by simpa [lam2Expr_val''] using grid_sound hX hU lam2Expr hl2B
      have hl2 : (⟨max 0 l2B.lo, l2B.hi⟩ : GridInterval).Contains (lam2 z (yRoot z)) := by
        refine ⟨?_, hl2_raw.2⟩
        simp only [GridInterval.rational, GridInterval.scale]
        rcases le_total 0 l2B.lo with h0 | h0
        · rw [max_eq_right h0]; exact hl2_raw.1
        · rw [max_eq_left h0]; push_cast; simp only [zero_div]; exact hl2nn
      have hl1 : l1B.Contains (lam1 z (yRoot z)) := by simpa [lam1Expr_val''] using grid_sound hX hU lam1Expr hl1B
      have hres : resB.Contains (residual z (yRoot z)) := by
        simpa [residualExpr_val''] using grid_sound hX hU residualExpr hresB
      have g_nonneg : ∀ {G : GridInterval} {v : ℝ}, 0 ≤ G.lo → G.Contains v → 0 ≤ v := by
        intro G v hG hGv
        have hlo : (0 : ℝ) ≤ (G.rational.lo : ℝ) := by
          simp only [GridInterval.rational, GridInterval.scale]; push_cast
          exact div_nonneg (by exact_mod_cast hG) (by norm_num)
        exact hlo.trans hGv.1
      have h_l1 : 0 ≤ lam1 z (yRoot z) := g_nonneg hpos'.1 hl1
      have h_nv : 0 ≤ nu z (yRoot z) := g_nonneg hpos'.2.2.1 hnv
      have h_ev : 0 ≤ eta z (yRoot z) := g_nonneg hpos'.2.2.2.1 hev
      have h_res : residual z (yRoot z) ≤ 0 := by
        have hhi : (resB.rational.hi : ℝ) ≤ 0 := by
          simp only [GridInterval.rational, GridInterval.scale]; push_cast
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hpos'.2.2.2.2.1) (by norm_num)
        exact hres.2.trans hhi
      have h_2e : 0 ≤ 2 * eta z (yRoot z) - lam2 z (yRoot z) := by
        have hsum := GridInterval.sub_sound (GridInterval.add_sound hev hev) hl2
        rw [show eta z (yRoot z) + eta z (yRoot z) - lam2 z (yRoot z) =
          2 * eta z (yRoot z) - lam2 z (yRoot z) by ring] at hsum
        exact g_nonneg hpos'.2.2.2.2.2 hsum
      refine ⟨?_, h_ev, h_2e, h_res, ?_⟩
      · intro f
        fin_cases f <;> simp [wCalib, h_l1, hl2nn, h_nv]
      · intro mask hmask l q n hn
        have hbox := List.all_eq_true.mp h16' mask hmask
        have hsum : (S27.sumBoxes ((S27.maskLabels mask).map
            (frameLoadBox aB bB X l1B ⟨max 0 l2B.lo, l2B.hi⟩ nvB evB))).Contains
            (normal (legA z) (legB z) * S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask) := by
          rw [frame_force_of_mask]
          apply S27.sumBoxes_sound
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          apply List.forall₂_same.mpr
          intro j _
          rw [frameLoad_eq hz0 hz1 j]
          exact frameLoadBox_sound' ha hb hX hl1 hl2 hnv hev j
        exact norm_prefixForce_of_frame hz0 hz1 l q hn mask (S27.unitBox_sound hsum hbox) rfl

structure ToEventRow where
  Z : RationalInterval
  Y : RationalInterval

def ToEventRow.data (r : ToEventRow) : Option (S27.ForestBoxes × ℚ) := do
  if !yRootBoxCheckSplit 4 r.Z r.Y then none else
  match toEventCalibData r.Z r.Y with
  | none => none
  | some _ =>
    if !totalLenExpr.gridHi r.Z r.Y 1 then none else
    let X := GridInterval.round r.Z
    let U := GridInterval.round r.Y
    let a ← gridBounds X U S27.aExpr
    let b ← gridBounds X U S27.bExpr
    let m ← gridBounds X U massExpr
    some (⟨a, b, q0Box, q0Box⟩, m.rational.hi)

def ToEventRow.check (r : ToEventRow) (gates : List S27.Gate) : Bool :=
  decide (gates.length = 10) &&
    gates.zipIdx.all (fun (g, i) =>
      g.alphabetCheck (S27.FiniteGateFirstCell.alphabet i) &&
        decide (g.masks = S27.LowOrderCover.groupMasks i)) &&
    match r.data with
    | none => false
    | some (B, m) => S27.checkGates B m gates

private lemma toEvent_data_sound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (hl2nn : 0 ≤ lam2 z (yRoot z))
    {r : ToEventRow} {B : S27.ForestBoxes} {m : ℚ}
    (hz : r.Z.Contains z) (hd : r.data = some (B, m)) :
    B.Contains z (l0 z) q0 ∧ s26Mass z ≤ (m : ℝ) ∧ totalLength z ≤ 1 ∧
      (∀ f, 0 ≤ wCalib z f) ∧ 0 ≤ eta z (yRoot z) ∧
      0 ≤ 2 * eta z (yRoot z) - lam2 z (yRoot z) ∧
      residual z (yRoot z) ≤ 0 ∧
      ∀ mask ∈ strict16Masks, ∀ l q : ℝ, ∀ n : ℂ, ‖n‖ = 1 →
        ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
  unfold ToEventRow.data at hd
  split at hd
  · contradiction
  · rename_i hyc
    have hyc' : yRootBoxCheckSplit 4 r.Z r.Y = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using hyc
    have hY : r.Y.Contains (yRoot z) := yRootBoxCheckSplit_sound hz0 hz1 r.Z hz hyc'
    split at hd
    · contradiction
    · rename_i calTuple hcal
      rcases calTuple with ⟨l1B, l2B', nvB, evB⟩
      have hcal' := toEventCalibData_sound hz0 hz1 hl2nn hz hY hcal
      split at hd
      · contradiction
      · rename_i hlen
        have hlen' : totalLenExpr.gridHi r.Z r.Y 1 = true := by
          simpa only [Bool.not_eq_true', Bool.not_eq_false] using hlen
        have hL1 : totalLength z ≤ 1 := by
          have hh := lt_of_gridHi hz hY hlen'
          rw [totalLenExpr_val'', Rat.cast_one] at hh
          exact hh.le
        set X := GridInterval.round r.Z
        set U := GridInterval.round r.Y
        cases ha : gridBounds X U S27.aExpr <;>
          cases hb : gridBounds X U S27.bExpr <;>
          cases hm : gridBounds X U massExpr <;>
          simp only [ha, hb, hm, bind, Option.bind, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hd
        rename_i a b m_1
        rcases hd with ⟨rfl, rfl⟩
        have hX := GridInterval.round_sound hz
        have hU := GridInterval.round_sound hY
        have ha' : a.Contains (legA z) := by simpa [aExpr_val''] using grid_sound hX hU S27.aExpr ha
        have hb' : b.Contains (legB z) := by simpa [bExpr_val''] using grid_sound hX hU S27.bExpr hb
        have hm' : s26Mass z ≤ (m_1.rational.hi : ℝ) := by
          have hh := (grid_sound hX hU massExpr hm).2
          rwa [massExpr_val''] at hh
        have hB : S27.ForestBoxes.Contains ⟨a, b, q0Box, q0Box⟩ z (l0 z) q0 := by
          refine ⟨ha', hb', ?_, q0Box_sound⟩
          change q0Box.Contains (cis (S27.entryAngle z (l0 z)))
          rw [show S27.entryAngle z (l0 z) = q0 by unfold S27.entryAngle l0 S28.theta; ring]
          exact q0Box_sound
        exact ⟨hB, hm', hL1, hcal'⟩

/-! ### Tactic `s26_to_event_certificate` -/

private theorem te_replayNil (B : S27.ForestBoxes) (m : ℚ) : S27.checkGates B m [] = true := rfl

private theorem te_replayCons (B : S27.ForestBoxes) (m : ℚ) (g : S27.Gate) (gs : List S27.Gate)
    (cs : Array (Array ComplexInterval)) (hcs : g.cachedChoices B = cs)
    (head : g.cachedCheck m cs = true) (tail : S27.checkGates B m gs = true) :
    S27.checkGates B m (g :: gs) = true := by
  have h : g.check B m = true := by rw [S27.Gate.check_eq_cached, hcs, head]
  change (g.check B m && S27.checkGates B m gs) = true
  simp only [h, tail, Bool.and_self]

private theorem replayToEventRow (r : ToEventRow) (gs : List S27.Gate)
    (B : S27.ForestBoxes) (m : ℚ)
    (halph : below30AlphCheck gs = true)
    (hd : r.data = some (B, m)) (hs : S27.checkGates B m gs = true) :
    r.check gs = true := by
  unfold ToEventRow.check
  have h1 : decide (gs.length = 10) = true := (Bool.and_eq_true _ _ |>.mp halph).1
  have h2 : gs.zipIdx.all (fun (g, i) =>
      g.alphabetCheck (S27.FiniteGateFirstCell.alphabet i) &&
        decide (g.masks = S27.LowOrderCover.groupMasks i)) = true :=
    (Bool.and_eq_true _ _ |>.mp halph).2
  simp only [h1, h2, hd, hs, Bool.and_self]

open Lean Meta Elab Tactic in
private def teCheckedAux (type proof : Expr) : TacticM Expr :=
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type proof)

open Lean in
private instance : ToExpr RationalInterval where
  toTypeExpr := mkConst ``RationalInterval
  toExpr v := mkApp2 (mkConst ``RationalInterval.mk) (toExpr v.lo) (toExpr v.hi)

open Lean in
instance : ToExpr ToEventRow where
  toTypeExpr := mkConst ``ToEventRow
  toExpr v := mkApp2 (mkConst ``ToEventRow.mk) (toExpr v.Z) (toExpr v.Y)

open Lean Meta Elab Tactic in
private unsafe def evalToEventData (e : Expr) : TacticM (Option (S27.ForestBoxes × Rat)) :=
  evalExpr (Option (S27.ForestBoxes × Rat)) (toTypeExpr (Option (S27.ForestBoxes × Rat))) e

open Lean Meta Elab Tactic in
private unsafe def replayToEventGates (B m gs : Expr) : TacticM Expr := do
  let current ← whnf gs
  if current.isAppOf ``List.nil then
    return mkApp2 (mkConst ``te_replayNil) B m
  unless current.isAppOf ``List.cons do
    throwError "expected a closed list of S26 gates"
  let args := current.getAppArgs
  let g := args[1]!
  let tail := args[2]!
  let choice := mkApp2 (mkConst ``S27.Gate.cachedChoices) B g
  let literal := toExpr (← evalExpr (Array (Array ComplexInterval))
    (toTypeExpr (Array (Array ComplexInterval))) choice)
  let hChoices ← teCheckedAux (← mkEq choice literal) (← mkEqRefl literal)
  let check := mkApp3 (mkConst ``S27.Gate.cachedCheck) g m literal
  let valid ← teCheckedAux (← mkEq check (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let rest ← replayToEventGates B m tail
  return mkAppN (mkConst ``te_replayCons) #[B, m, g, tail, literal, hChoices, valid, rest]

open Lean in
private def toEventArgs? (goal : Expr) : Option (Expr × Expr) := do
  let (_, lhs, rhs) ← goal.eq?
  if lhs.isAppOfArity ``ToEventRow.check 2 && rhs.isConstOf ``Bool.true then
    let args := lhs.getAppArgs
    args[0]?.bind fun row => args[1]?.map fun gs => (row, gs)
  else none

open Lean in
@[noinline] private def quoteToEventBounds (bounds : S27.ForestBoxes × Rat) : Expr × Expr × Expr :=
  (toExpr (some bounds), toExpr bounds.1, toExpr bounds.2)

open Lean Meta Elab Tactic in
@[noinline] private unsafe def finishToEventRow (row gs literal bExpr mExpr : Expr) : TacticM Expr := do
  let dataExpr := mkApp (mkConst ``ToEventRow.data) row
  let verified ← teCheckedAux (← mkEq dataExpr literal) (← mkEqRefl literal)
  let alphExpr := mkApp (mkConst ``below30AlphCheck) gs
  let halph ← teCheckedAux (← mkEq alphExpr (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let hgates ← replayToEventGates bExpr mExpr gs
  return mkAppN (mkConst ``replayToEventRow) #[row, gs, bExpr, mExpr, halph, verified, hgates]

open Lean Meta Elab Tactic in
private unsafe def toEventProof (row gs : Expr) : TacticM Expr := do
  let value ← evalToEventData (mkApp (mkConst ``ToEventRow.data) row)
  let some bounds := value
    | throwError "the S26 to-event row check found an empty enclosure"
  let args := quoteToEventBounds bounds
  finishToEventRow row gs args.1 args.2.1 args.2.2

open Lean Meta Elab Tactic in
private unsafe def evalToEventUnsafe : TacticM Unit :=
  closeMainGoalUsing `s26_to_event_certificate fun goal _ =>
    match toEventArgs? goal with
    | none => throwError "expected an S26 to-event row check"
    | some args => toEventProof args.1 args.2

open Lean Elab Tactic in
@[implemented_by evalToEventUnsafe]
private opaque evalToEvent : TacticM Unit

open Lean Elab Tactic in
elab "s26_to_event_certificate" : tactic => evalToEvent

/-! ### Global optimality on any certified `[zEvent, 1/4]` cell -/

private theorem toEvent_gate_mass_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    {B : S27.ForestBoxes} {mU : ℚ}
    (hB : B.Contains z (l0 z) q0) (hmU : s26Mass z ≤ (mU : ℝ))
    {g : S27.Gate} (hg : g.check B mU = true)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k)
    (hs : S27.AtomicContacts z (l0 z) q0 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K (S27.forestNormal z (l0 z) q0 n f))
    (hcuts : ∀ j < k, ∃ mask, (mask ∈ g.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i : S27.AtomicSource,
        S27.sourceForce z (l0 z) q0 n (fun f => g.weight f) g.split i ≠ 0 →
      (mask.testBit (S27.sourceLabel i).val = true ↔
        if flip then j < visit (S27.sourceLabel i) else visit (S27.sourceLabel i) ≤ j)) :
    s26Mass z * m ≤ ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ := by
  have hparam : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, by linarith only [hz1]⟩
  have hparam_cc : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, by linarith only [hz1]⟩
  simp only [S27.Gate.check, Bool.and_eq_true_iff] at hg
  have hw : ∀ f, 0 ≤ (g.weight f : ℝ) := fun f => by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hg.1.1 f (List.mem_finRange f))
  have hM : s26Mass z < ∑ f, (g.weight f : ℝ) := by
    apply hmU.trans_lt
    have hh : mU < g.mass := of_decide_eq_true hg.1.2
    unfold S27.Gate.mass at hh
    exact_mod_cast hh
  apply (mul_le_mul_of_nonneg_right hM.le hm).trans
  refine S27.finite_mass_le_traversal hparam_cc x visit k m hs (fun f => g.weight f) hw g.split hv hforest ?_
  intro j hj
  obtain ⟨mask, hmask, flip, he⟩ := hcuts j hj
  let w (f : Fin 10) : ℝ := g.weight f
  let c := S27.sourceForce z (l0 z) q0 n w g.split
  have hN : ‖S27.prefixForce z (l0 z) q0 n w g.split mask‖ ≤ 1 := by
    rcases hmask with hmem | rfl
    · exact B.checked_cut_le hparam hB mask g.weight g.split (List.all_eq_true.mp hg.2 mask hmem) hn
    · simp [S27.prefixForce, Nat.zero_testBit]
  rw [S27.prefixForce_agrees n w g.split visit j mask flip he] at hN
  cases flip
  · exact hN
  · have hb : ∑ i, c i = 0 := S27.finite_force_balance hparam_cc (l0 z) q0 n w g.split
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i => visit (S27.sourceLabel i) ≤ j)] at hb
    simp only [not_le] at hb
    change ‖∑ i ∈ Finset.univ.filter (fun i => visit (S27.sourceLabel i) ≤ j), c i‖ ≤ 1
    rw [eq_neg_of_add_eq_zero_left hb, norm_neg]
    exact hN

theorem ToEventRow.exact_on_cell {row : ToEventRow} {gates : List S27.Gate}
    (hcheck : row.check gates = true)
    {z : ℝ} (hz0 : zEvent ≤ z) (hz1 : z ≤ 1 / 4) (h15 : 1 / 5 ≤ z)
    (hz : row.Z.Contains z) :
    optimum z = ENNReal.ofReal (totalLength z) := by
  have hzpos : 0 < z := by linarith only [h15]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzIoo : z ∈ Ioo (0 : ℝ) 1 := ⟨hzpos, by linarith only [hz1]⟩
  have hzIcc : z ∈ Icc (0 : ℝ) 1 := ⟨hzpos.le, by linarith only [hz1]⟩
  have hl2nn : 0 ≤ lam2 z (yRoot z) := lam2_nonneg_above hz0 hz1
  simp only [ToEventRow.check, Bool.and_eq_true_iff] at hcheck
  rcases hcheck with ⟨⟨hlen, halph⟩, hdata⟩
  cases hd : row.data with
  | none => simp [hd] at hdata
  | some bm =>
    rcases bm with ⟨B, mU⟩
    rw [hd] at hdata
    obtain ⟨hB, hmU, hL1, hwCalib, hEta, h2e, hRes, h16⟩ :=
      toEvent_data_sound hzpos hzlt hl2nn hz hd
    have hsmall : legA z * legB z * s26Mass z ≤ 1 := by
      unfold s26Mass
      have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
      have hb0 : 0 < legB z := legB_pos hzpos
      rwa [mul_div_cancel₀ _ (mul_pos ha0 hb0).ne']
    have hlower : ∀ γ : Curve, Rectifiable γ → EscapesAt z γ →
        ENNReal.ofReal (totalLength z) ≤ length γ := by
      intro γ hγ he
      have hlen_eq : totalLength z = legA z * legB z * s26Mass z := by
        unfold s26Mass
        have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
        have hb0 : 0 < legB z := legB_pos hzpos
        rw [mul_div_cancel₀ _ (mul_pos ha0 hb0).ne']
      rw [hlen_eq]
      apply lower_of_finite_chains hzIoo _ γ hγ he
      intro xs hne m hm hf
      let K : Set ℂ := {x | x ∈ xs}
      obtain ⟨base, hn, hext, hull, hbase, hmin⟩ := exists_shortest_extreme_traversal xs
      have hne' : base ≠ [] := by
        obtain ⟨x, rest, hxs⟩ := List.exists_cons_of_ne_nil hne
        have hx := subset_convexHull ℝ K (show x ∈ K by simp [K, hxs])
        intro hnil; rw [← hull, hnil] at hx; simp at hx
      obtain ⟨x0, hx0⟩ := Set.nonempty_def.mpr (show {x | x ∈ base}.Nonempty by
        obtain ⟨u, us, h⟩ := List.exists_cons_of_ne_nil hne'
        exact ⟨u, by simp [h]⟩)
      have hsupport (n : ℂ) : support {y | y ∈ base} n = support K n := by
        rw [← support_convexHull_eq (List.finite_toSet base).isCompact ⟨x0, hx0⟩ n,
          hull, support_convexHull_eq (List.finite_toSet xs).isCompact]
        obtain ⟨p, ps, hxs⟩ := List.exists_cons_of_ne_nil hne
        exact ⟨p, by simp [K, hxs]⟩
      have hs' (n : ℂ) (hu : ‖n‖ = 1) : m ≤ supportCost (legA z) (legB z) {y | y ∈ base} n := by
        simpa only [supportCost, hsupport] using hf n hu
      rcases S28.flat_or_oriented_anchors base hne' hn with hflat | ⟨ys, hy, ⟨A⟩⟩
      · obtain ⟨p, hp, n, hu, hflat⟩ := hflat
        have h := (hs' n hu).trans (S29.supportCost_le_of_zero_width (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _) (legs_sq hzpos.le (by linarith only [hz1])) hp hu hflat)
        change m ≤ legA z * legB z * chainLength base at h
        have hM : 0 ≤ s26Mass z := by
          have hA := A0_pos hzpos (by linarith only [hz1]) (yRoot z)
          have hB := B0_pos hzpos hzlt (yRoot z)
          unfold s26Mass totalLength
          have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
          have hb0 : 0 < legB z := legB_pos hzpos
          positivity
        have h₁ := mul_le_mul_of_nonneg_left h hM
        have h₂ := mul_le_mul_of_nonneg_right hsmall (chainLength_nonneg base)
        exact (show s26Mass z * m ≤ chainLength base by nlinarith only [h₁, h₂]).trans hbase
      · have hL : chainLength ys = chainLength base := by
          rcases hy with rfl | rfl <;> [rfl; exact chainLength_reverse _]
        have hymem (x : ℂ) : x ∈ ys ↔ x ∈ base := by rcases hy with rfl | rfl <;> simp
        have hyeq : {x | x ∈ ys} = {x | x ∈ base} := Set.ext hymem
        have hyp : ys.Perm base := by
          rcases hy with rfl | rfl <;> [exact .rfl; exact List.reverse_perm _]
        have hm' : ∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws :=
          fun ws hp => hL.le.trans (hmin ws (hp.trans hyp))
        have hny : ys.Nodup := hn.perm hyp.symm
        have hey : ∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ := by
          rw [hyeq, hull, ← hext]; exact fun _ hx => (hymem _).mp hx
        have hsy (n : ℂ) (hu : ‖n‖ = 1) : m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n := by
          rw [hyeq]; exact hs' n hu
        refine (?_ : s26Mass z * m ≤ chainLength ys).trans (hL.le.trans hbase)
        obtain ⟨pt, order, hpt, hmem, hcy, _, _, _, h₁, h₂, ht⟩ :=
          below30_contacts_chronological_fifth A h15 hz1 hny hey hm'
        let x (i : ℕ) := ys.getD i 0
        let v (i : Fin 25) := ys.idxOf (pt i)
        let k := ys.length - 1
        have hv' (i : Fin 25) : v i < ys.length := List.idxOf_lt_length (hmem i)
        have hv (i : Fin 25) : v i ≤ k := by have h := hv' i; omega
        have heq (i : Fin 25) : x (v i) = pt i := by
          simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv' i), Option.getD_some]
          exact List.getElem_idxOf (hv' i)
        have hforest (f : Fin 10) := hsy (S27.forestNormal z (l0 z) q0 (cis A.angle) f)
          (by rw [S27.forestNormal, norm_mul, norm_cis, norm_cis, mul_one])
        have hpt' : S27.AtomicContacts z (l0 z) q0 (cis A.angle) {x | x ∈ ys} (fun i => x (v i)) := by
          simpa only [heq] using hpt
        have hys_map : ys = (List.range (k + 1)).map x := by
          apply List.ext_getElem
          · simp [k]; have := A.first.isLt; omega
          · intro i hi hj
            simp only [x, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, Option.getD_some]
        conv_rhs => rw [hys_map, chainLength_range_map]
        obtain ⟨g, hg, hcuts⟩ := S27.EndpointOrder.endpoint_order_covered hcy h₁ h₂ v ht
        by_cases h10 : g = 10
        · subst g
          rw [← sum_wCalib_eq_s26Mass hzpos hzlt]
          apply S27.finite_mass_le_traversal hzIcc x v k m hpt' (wCalib z) hwCalib (splitCalib z) hv hforest
          intro j _
          obtain ⟨mask, hmask, flip, he⟩ := hcuts j
          have he' := S27.prefixForce_agrees (z := z) (l := l0 z) (q := q0) (cis A.angle)
            (wCalib z) (splitCalib z) v j mask flip (fun i hi => he _ (calib_nonzero_label i hi))
          have hup : ‖S27.prefixForce z (l0 z) q0 (cis A.angle) (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
            have hin : mask ∈ 0 :: S27.EndpointOrder.exactMasks := by
              simpa [S27.EndpointOrder.masks, or_comm] using hmask
            have hpart := of_decide_eq_true (List.all_eq_true.mp exactMasks_partition16 mask hin)
            rcases hpart with rfl | h6 | h16'
            · simp [S27.prefixForce, Nat.zero_testBit]
            · rcases List.mem_cons.mp h6 with rfl | h6
              · exact mask297_norm_le hzpos hzlt (l0 z) q0 (norm_cis _)
              rcases List.mem_cons.mp h6 with rfl | h6
              · exact mask4905_norm_le hzpos hzlt (l0 z) q0 (norm_cis _)
              rcases List.mem_cons.mp h6 with rfl | h6
              · exact mask1212416_norm_le hzpos hzlt (l0 z) q0 (norm_cis _)
              rcases List.mem_cons.mp h6 with rfl | h6
              · exact mask809_norm_le' hzpos hzlt hEta hRes (l0 z) q0 (norm_cis _)
              rcases List.mem_cons.mp h6 with rfl | h6
              · exact mask3309568_norm_le' hzpos hzlt hEta hRes (l0 z) q0 (norm_cis _)
              · have hm16 : mask = 163840 := by simpa using h6
                subst hm16
                exact mask163840_norm_le hzpos hzlt hl2nn h2e (l0 z) q0 (norm_cis _)
            · exact h16 mask h16' (l0 z) q0 (cis A.angle) (norm_cis _)
          rw [he'] at hup
          cases flip
          · exact hup
          · let c := S27.sourceForce z (l0 z) q0 (cis A.angle) (wCalib z) (splitCalib z)
            change ‖∑ i ∈ Finset.univ.filter (fun i => j < v (S27.sourceLabel i)), c i‖ ≤ 1 at hup
            have hb : ∑ i, c i = 0 :=
              S27.finite_force_balance hzIcc (l0 z) q0 (cis A.angle) (wCalib z) (splitCalib z)
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun i => v (S27.sourceLabel i) ≤ j)] at hb
            simp only [not_le] at hb
            change ‖∑ i ∈ Finset.univ.filter (fun i => v (S27.sourceLabel i) ≤ j), c i‖ ≤ 1
            rw [eq_neg_of_add_eq_zero_left hb, norm_neg]
            exact hup
        · have hlen' : gates.length = 10 := of_decide_eq_true hlen
          have hi : g < gates.length := by rw [hlen']; omega
          let gate := gates[g]
          have hmem : gate ∈ gates := List.getElem_mem hi
          have hall := List.all_eq_true.mp halph
          rw [List.forall_mem_zipIdx'] at hall
          obtain ⟨ha, hmm⟩ := Bool.and_eq_true_iff.mp (hall g hi)
          have hmask : gate.masks = S27.LowOrderCover.groupMasks g := of_decide_eq_true hmm
          have hgc : gate.check B mU = true :=
            List.all_eq_true.mp hdata gate hmem
          apply toEvent_gate_mass_le hzpos hzlt hB hmU hgc (norm_cis _) x v k hm hv hpt' hforest
          intro j _
          obtain ⟨mask, hM, flip, he⟩ := hcuts j
          simp only [S27.EndpointOrder.alphabet, S27.EndpointOrder.masks, h10, if_false] at he hM
          rw [← hmask] at hM
          exact ⟨mask, hM, flip, fun i hi => he _ (gate.alphabetCheck_sound ha i hi)⟩
    apply le_antisymm (optimum_le h15 hz1)
    apply le_sInf
    rintro l ⟨γ, he, hr, rfl⟩
    exact hlower γ hr he

end Bellman.SO2.S26
