import Bellman.RightPilot.BandReplay
import Bellman.RightPilot.Exact

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval (Expression)
open Bellman.SO2.RationalInterval.Expression
open scoped ENNReal Bellman.SO2.S28
namespace Bellman.RightPilot

/-- Residual order class after removing all ten certified non-template groups.
The physical visit time, not a tie-breaking label index, determines each cut. -/
def Template (z : ℝ) (ys : List ℂ) (A : S28.Anchors ys) : Prop :=
  ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)),
    S27.AtomicContacts z (l0 z) q0 (cis A.angle) {x | x ∈ ys} pt ∧
    (∀ i, pt i ∈ ys) ∧ CyclicEndRemoval (List.finRange 25) order ∧
    pt 24 = ys.get A.first ∧ pt 12 = ys.get A.middle ∧ pt 0 = ys.get A.last ∧
    order.idxOf 24 < order.idxOf 12 ∧ order.idxOf 12 < order.idxOf 0 ∧
    order.Pairwise (fun i j => ys.idxOf (pt i) ≤ ys.idxOf (pt j)) ∧
    ∀ j : ℕ, ∃ mask, (mask ∈ S27.EndpointOrder.masks 10 ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ S27.EndpointOrder.alphabet 10,
        (mask.testBit (i : Fin 25).val = true ↔
          if flip then j < ys.idxOf (pt i) else ys.idxOf (pt i) ≤ j)

def TemplateLower (z : ℝ) : Prop :=
  ∀ (ys : List ℂ) (A : S28.Anchors ys), ys.Nodup →
    (∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ) →
    (∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws) →
    ∀ m : ℝ, 0 ≤ m →
    (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n) →
    Template z ys A → s26Mass z * m ≤ chainLength ys

private theorem band_mass_value (z : ℝ) : massExpr.value z (yRoot z) = s26Mass z := by
  have a : S27.aExpr.value z (yRoot z) = legA z := by
    change Real.sqrt (((1 : ℚ) : ℝ) - z) = Real.sqrt (1 - z)
    rw [Rat.cast_one]
  have b : S27.bExpr.value z (yRoot z) = legB z := by
    simp [S27.bExpr, S27.zExpr, Expression.value, legB]
  simp only [massExpr, totalLenExpr, A0Expr, B0Expr, akExpr, s26dExpr, s26kExpr,
    S27.zExpr, yExpr, Expression.value, s26Mass, totalLength, A0, B0, d, k, a, b]
  push_cast
  ring_nf


private theorem Band.sound {z : ℝ} (r : Band) {B : S27.ForestBoxes} {m : ℚ}
    (hz : r.Z.Contains z) (hd : r.data = some (B,m)) :
    B.Contains z (l0 z) q0 ∧ s26Mass z ≤ (m : ℝ) := by
  unfold Band.data at hd
  split at hd
  · contradiction
  rename_i hc
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : ((6/25 : ℚ) : ℝ) ≤ r.Z.lo := Rat.cast_le.mpr hc.1.1.1
  have hhi : (r.Z.hi : ℝ) ≤ ((1/4 : ℚ) : ℝ) := Rat.cast_le.mpr hc.1.1.2
  push_cast at hlo hhi
  have hy := root_window r.Z r.Y hlo hhi hz hc.1.2 hc.2
  have ae : S27.aExpr.value z (yRoot z) = legA z := by
    change Real.sqrt (((1 : ℚ) : ℝ) - z) = Real.sqrt (1 - z)
    rw [Rat.cast_one]
  have be : S27.bExpr.value z (yRoot z) = legB z := by rfl
  set X := GridInterval.round r.Z
  set U := GridInterval.round r.Y
  cases ha : gridBounds X U S27.aExpr <;>
    cases hb : gridBounds X U S27.bExpr <;>
    cases hm : gridBounds X U massExpr <;>
    simp only [ha, hb, hm, bind, Option.bind, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hd
  rename_i a b mi
  rcases hd with ⟨rfl, rfl⟩
  have hX := GridInterval.round_sound hz
  have hU := GridInterval.round_sound hy
  have HA := grid_sound hX hU S27.aExpr ha
  have HB := grid_sound hX hU S27.bExpr hb
  have HM := (grid_sound hX hU massExpr hm).2
  rw [ae] at HA
  rw [be] at HB
  rw [band_mass_value] at HM
  refine ⟨⟨HA, HB, ?_, q0Box_sound⟩, HM⟩
  change q0Box.Contains (cis (S27.entryAngle z (l0 z)))
  rw [show S27.entryAngle z (l0 z) = q0 by unfold S27.entryAngle l0 S28.theta; ring]
  exact q0Box_sound

private theorem gate_mass_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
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


/-- Transfer a certified band to all rectifiable competitors. Only the template
class needs further work. The ten other classes use independent gate weights. -/
theorem Band.reduce {row : Band} {gates : List S27.Gate}
    (hcheck : row.check gates = true) {z : ℝ} (ha : 6/25 ≤ z) (hb : z ≤ zEvent)
    (hz : row.Z.Contains z) (htemplate : TemplateLower z) :
    optimum z = ENNReal.ofReal (totalLength z) := by
  have hz1 := hb.trans zEvent_mem_slab.2
  have h15 : 1/5 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  have hzlt : z < 3/4 := by linarith
  have hzIoo : z ∈ Ioo (0 : ℝ) 1 := ⟨hzpos, by linarith⟩
  simp only [Band.check, below30AlphCheck, Bool.and_eq_true_iff] at hcheck
  rcases hcheck with ⟨⟨hlen, halph⟩, hdata⟩
  cases hd : row.data with
  | none => simp [hd] at hdata
  | some bm =>
    rcases bm with ⟨B, mU⟩
    rw [hd] at hdata
    obtain ⟨hB, hmU⟩ := row.sound hz hd
    have hsmall : legA z * legB z * s26Mass z ≤ 1 := by
      have hA : legA z ≤ 9/10 := by nlinarith only [ha, legA_sq hzIoo.2.le]
      have hB' : legB z ≤ 1/2 := by nlinarith only [hz1, legB_sq hzpos.le]
      have hAB := mul_le_mul hA hB' (legB_pos hzpos).le (by norm_num)
      have hn := mul_nonneg (legA_pos hzIoo.2).le (legB_pos hzpos).le
      exact (mul_le_mul_of_nonneg_left (mass_bound ha hb).le hn).trans (by linarith only [hAB])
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
        obtain ⟨pt, order, hpt, hmem, hcy, hF, hM, hT, h₁, h₂, ht⟩ :=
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
        obtain ⟨g, hg, hcuts⟩ := S27.EndpointOrder.endpoint_order_covered hcy h₁ h₂ v ht
        by_cases h10 : g = 10
        · subst g
          exact htemplate ys A hny hey hm' m hm hsy
            ⟨pt, order, hpt, hmem, hcy, hF, hM, hT, h₁, h₂, ht, hcuts⟩
        · conv_rhs => rw [hys_map, chainLength_range_map]
          have hlen' : gates.length = 10 := of_decide_eq_true hlen
          have hi : g < gates.length := by rw [hlen']; omega
          let gate := gates[g]
          have hmem : gate ∈ gates := List.getElem_mem hi
          have hall := List.all_eq_true.mp halph
          rw [List.forall_mem_zipIdx'] at hall
          obtain ⟨ha, hmm⟩ := Bool.and_eq_true_iff.mp (hall g hi)
          have hmask : gate.masks = S27.LowOrderCover.groupMasks g := of_decide_eq_true hmm
          have hgc : gate.check B mU = true :=
            List.all_eq_true.mp hdata gate hmem
          apply gate_mass_le hzpos hzlt hB hmU hgc (norm_cis _) x v k hm hv hpt' hforest
          intro j _
          obtain ⟨mask, hM, flip, he⟩ := hcuts j
          simp only [S27.EndpointOrder.alphabet, S27.EndpointOrder.masks, h10, if_false] at he hM
          rw [← hmask] at hM
          exact ⟨mask, hM, flip, fun i hi => he _ (gate.alphabetCheck_sound ha i hi)⟩
    apply le_antisymm (optimum_le h15 hz1)
    apply le_sInf
    rintro l ⟨γ, he, hr, rfl⟩
    exact hlower γ hr he

end Bellman.RightPilot
