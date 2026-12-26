import Bellman.RightPilot.RefinedContacts
import Bellman.RightPilot.Edge

open Set Bellman.SO2 Bellman.SO2.S26
open scoped ENNReal Bellman.SO2.S28
namespace Bellman.RightPilot.Refined

/-- Each of the twelve non-template groups can have its own enclosure
and weights, but the same weights must control all cuts of that group. -/
def Certified (z : ℝ) : Prop :=
  ∀ g < 12, ∃ (B : S27.ForestBoxes) (mU : ℚ) (gate : S27.Gate),
    B.Contains z (parameter z) q0 ∧ s26Mass z ≤ (mU:ℝ) ∧
    gate.alphabetCheck (alphabet g) = true ∧ gate.masks = masks g ∧ gate.check B mU = true

private theorem adaptive_lower {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (ht : S28.theta z ∈ Ioo 0 (Real.pi/4))
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidFor z σ M w)
    {ys : List ℂ} (A : S28.Anchors ys) (hn : ys.Nodup)
    (he : ∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ)
    (hmin : ∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws)
    {m : ℝ} (hm : 0 ≤ m)
    (hsy : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n)
    (pt : Fin 25 → ℂ)
    (hc : S27.AtomicContacts z (parameter z) q0 (cis A.angle) {x | x ∈ ys} pt)
    (hmem : ∀ i, pt i ∈ ys)
    (hF : pt 24 = ys.get A.first) (hM : pt 12 = ys.get A.middle) (hT : pt 0 = ys.get A.last)
    (cuts : ∀ j : ℕ, ∃ mask, (mask ∈ masks 12 ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet 12, (mask.testBit (i : Fin 25).val = true ↔
        if flip then j < ys.idxOf (pt i) else ys.idxOf (pt i) ≤ j)) :
    M * m ≤ chainLength ys := by
  obtain ⟨σ,hs,c,s,hfc,hsf,eq,hmax,cross,hc0,hsθ⟩ :=
    Selection.select_template hz A hn he pt hc hmem hF hM hT cuts
  obtain ⟨p,hp,mem,shared,pc,ps,lo,hi⟩ := moving_contacts hz hc hmem
    (List.get_mem ys c) (List.get_mem ys s) hmax eq hc0 hsθ
  have pf : p 14 = ys.get A.first := (shared 14 24 rfl).trans hF
  have pl : p 0 = ys.get A.last := (shared 0 0 rfl).trans hT
  have sup (i : Fin 15) :
      SupportsOn {x | x ∈ ys} (aeDirection z σ (cis A.angle) i) (p i) := by
    intro x hx
    rw [hp.1 i]
    exact dot_le_support (List.finite_toSet ys).isCompact hx _
  obtain ⟨order,ho,time⟩ := moving_order hn he hmin p ht hs mem sup
    (by rw [pf,pl]; exact A.tangential_lt) (by rw [pc,ps]; exact cross) lo hi
  let v (i : Fin 15) := ys.idxOf (p i)
  have fc : v 14 < v 7 := by
    dsimp only [v]
    rw [pf,pc,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact hfc
  have sf : v 8 ≤ v 14 := by
    dsimp only [v]
    rw [pf,ps,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact hsf
  let u (i : Fin 25) := ys.idxOf (pt i)
  have same (i q) (e : aeTo25 i = some q) : v i = u q := by simp only [u,v,shared i q e]
  obtain ⟨w, hw⟩ := weights σ hs
  let x (i : ℕ) := ys.getD i 0
  let k := ys.length - 1
  have hv' (i : Fin 15) : v i < ys.length := List.idxOf_lt_length (mem i)
  have hv (i : Fin 15) : v i ≤ k := by have h := hv' i; omega
  have heq (i : Fin 15) : x (v i) = p i := by
    simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv' i), Option.getD_some]
    exact List.getElem_idxOf (hv' i)
  have hys : ys = (List.range (k + 1)).map x := by
    apply List.ext_getElem
    · simp [k]; have := A.first.isLt; omega
    · intro i hi hj
      simp only [x, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
  have hxc : aeContacts z σ (cis A.angle) {x | x ∈ ys} (fun i => x (v i)) := by
    simpa only [heq] using hp
  conv_rhs => rw [hys, chainLength_range_map]
  exact (mul_le_mul_of_nonneg_right hw.mass hm).trans
    (ae_finite_mass_le_traversal hz σ x v k m hxc w (hw.nonneg 0) (hw.nonneg 1) (hw.nonneg 2)
      (hw.nonneg 3) hw.first (hw.nonneg 4) hw.second hv
      (fun α => hsy _ (by rw [norm_mul, norm_cis, norm_cis, mul_one]))
      (fun j _ => physical_bound_for hz (norm_cis A.angle) hw ho time fc sf same j (cuts j)))

private theorem gate_mass_le {z M : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    {B : S27.ForestBoxes} {mU : ℚ}
    (hB : B.Contains z (parameter z) q0) (hmU : M ≤ (mU : ℝ))
    {g : S27.Gate} (hg : g.check B mU = true)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k)
    (hs : S27.AtomicContacts z (parameter z) q0 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K (S27.forestNormal z (parameter z) q0 n f))
    (hcuts : ∀ j < k, ∃ mask, (mask ∈ g.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i : S27.AtomicSource,
        S27.sourceForce z (parameter z) q0 n (fun f => g.weight f) g.split i ≠ 0 →
      (mask.testBit (S27.sourceLabel i).val = true ↔
        if flip then j < visit (S27.sourceLabel i) else visit (S27.sourceLabel i) ≤ j)) :
    M * m ≤ ∑ j ∈ Finset.range k, ‖x (j + 1) - x j‖ := by
  have hparam : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, by linarith only [hz1]⟩
  have hparam_cc : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, by linarith only [hz1]⟩
  simp only [S27.Gate.check, Bool.and_eq_true_iff] at hg
  have hw : ∀ f, 0 ≤ (g.weight f : ℝ) := fun f => by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hg.1.1 f (List.mem_finRange f))
  have hM : M < ∑ f, (g.weight f : ℝ) := by
    apply hmU.trans_lt
    have hh : mU < g.mass := of_decide_eq_true hg.1.2
    unfold S27.Gate.mass at hh
    exact_mod_cast hh
  apply (mul_le_mul_of_nonneg_right hM.le hm).trans
  refine S27.finite_mass_le_traversal hparam_cc x visit k m hs (fun f => g.weight f) hw g.split hv hforest ?_
  intro j hj
  obtain ⟨mask, hmask, flip, he⟩ := hcuts j hj
  let w (f : Fin 10) : ℝ := g.weight f
  let c := S27.sourceForce z (parameter z) q0 n w g.split
  have hN : ‖S27.prefixForce z (parameter z) q0 n w g.split mask‖ ≤ 1 := by
    rcases hmask with hmem | rfl
    · exact B.checked_cut_le hparam hB mask g.weight g.split (List.all_eq_true.mp hg.2 mask hmem) hn
    · simp [S27.prefixForce, Nat.zero_testBit]
  rw [S27.prefixForce_agrees n w g.split visit j mask flip he] at hN
  cases flip
  · exact hN
  · have hb : ∑ i, c i = 0 := S27.finite_force_balance hparam_cc (parameter z) q0 n w g.split
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i => visit (S27.sourceLabel i) ≤ j)] at hb
    simp only [not_le] at hb
    change ‖∑ i ∈ Finset.univ.filter (fun i => visit (S27.sourceLabel i) ≤ j), c i‖ ≤ 1
    rw [eq_neg_of_add_eq_zero_left hb, norm_neg]
    exact hN


/-- Checked fixed forests may be replaced group by group. Each replacement
must control all the same physical cuts, including ties. -/
def FixedAt (z M : ℝ) (g : ℕ) : Prop :=
  ∃ (B : S27.ForestBoxes) (mU : ℚ) (gate : S27.Gate),
    B.Contains z (parameter z) q0 ∧ M ≤ (mU:ℝ) ∧
    gate.alphabetCheck (alphabet g) = true ∧ gate.masks = masks g ∧ gate.check B mU = true

def DirectAt (z M : ℝ) (g : ℕ) : Prop :=
  ∀ {xs : List ℂ} (A : S28.Anchors xs), xs.Nodup →
    (∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ) →
    (∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) →
    ∀ {m : ℝ}, 0 ≤ m →
    (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) →
    ∀ pt : Fin 25 → ℂ,
    S27.AtomicContacts z (parameter z) q0 (cis A.angle) {x | x ∈ xs} pt →
    (∀ i, pt i ∈ xs) → pt 24 = xs.get A.first → pt 12 = xs.get A.middle →
    pt 0 = xs.get A.last →
    (∀ j : ℕ, ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, (mask.testBit (i : Fin 25).val = true ↔
        if flip then j < xs.idxOf (pt i) else xs.idxOf (pt i) ≤ j)) →
    M * m ≤ chainLength xs

/-- A target-independent lower bound for arbitrary rectifiable escapes.
The flat case needs only the physical length ceiling. The adaptive and
fixed groups use the very same dimensionless mass. -/
theorem lower_of_groups_at {z M : ℝ} (h15 : 1/5 ≤ z) (hz1 : z ≤ 1/4)
    (hsmall : legA z * legB z * M ≤ 1)
    (fixed : ∀ g < 12, FixedAt z M g ∨ DirectAt z M g)
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidFor z σ M w)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (legA z * legB z * M) ≤ length γ := by
  have hzpos : 0 < z := by linarith
  have hzlt : z < 3/4 := by linarith
  have hzIoo : z ∈ Ioo (0 : ℝ) 1 := ⟨hzpos, by linarith⟩
  have ht : S28.theta z ∈ Ioo 0 (Real.pi/4) := by
    have h' := turn_sorted h15 hz1 (show (9:Fin 25) < 10 by decide)
    change S28.theta z + Real.pi/2 < Real.pi - S28.theta z at h'
    exact ⟨(S28.theta_mem hzIoo).1,by linarith only [h']⟩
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
    rcases le_total 0 M with hM|hM
    · have h₁ := mul_le_mul_of_nonneg_left h hM
      have h₂ := mul_le_mul_of_nonneg_right hsmall (chainLength_nonneg base)
      exact (show M * m ≤ chainLength base by nlinarith only [h₁, h₂]).trans hbase
    · exact (mul_nonpos_of_nonpos_of_nonneg hM hm).trans (chainLength_nonneg xs)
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
    refine (?_ : M * m ≤ chainLength ys).trans (hL.le.trans hbase)
    obtain ⟨pt,hpt,hmem,hF,hM,hT,g,hg,hcuts⟩ :=
      contacts A h15 hz1 hny hey hm'
    by_cases top : g = 12
    · subst g
      exact adaptive_lower hzIoo ht weights A hny hey hm' hm hsy pt hpt hmem hF hM hT hcuts
    rcases (fixed g (by omega)).symm with hdir|hg'
    · exact hdir A hny hey hm' hm hsy pt hpt hmem hF hM hT hcuts
    obtain ⟨B, mU, gate, hB, hmU, ha, hmask, hgc⟩ := hg'
    let x (i : ℕ) := ys.getD i 0
    let v (i : Fin 25) := ys.idxOf (pt i)
    let k := ys.length - 1
    have hv' (i : Fin 25) : v i < ys.length := List.idxOf_lt_length (hmem i)
    have hv (i : Fin 25) : v i ≤ k := by have h := hv' i; omega
    have heq (i : Fin 25) : x (v i) = pt i := by
      simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv' i), Option.getD_some]
      exact List.getElem_idxOf (hv' i)
    have hforest (f : Fin 10) := hsy (S27.forestNormal z (parameter z) q0 (cis A.angle) f)
      (by rw [S27.forestNormal, norm_mul, norm_cis, norm_cis, mul_one])
    have hpt' : S27.AtomicContacts z (parameter z) q0 (cis A.angle) {x | x ∈ ys} (fun i => x (v i)) := by
      simpa only [heq] using hpt
    have hys_map : ys = (List.range (k + 1)).map x := by
      apply List.ext_getElem
      · simp [k]; have := A.first.isLt; omega
      · intro i hi hj
        simp only [x, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
    conv_rhs => rw [hys_map, chainLength_range_map]
    apply gate_mass_le hzpos hzlt hB hmU hgc (norm_cis _) x v k hm hv hpt' hforest
    intro j _
    obtain ⟨mask, hM, flip, he⟩ := hcuts j
    rw [← hmask] at hM
    exact ⟨mask, hM, flip, fun i hi => he _ (gate.alphabetCheck_sound ha i hi)⟩

/-- Older Z certificates also bound every smaller target. -/
theorem lower_of_groups {z M : ℝ} (h15 : 1/5 ≤ z) (hz1 : z ≤ 1/4)
    (mass : s26Mass z ≤ 21/10) (hMZ : M ≤ s26Mass z)
    (fixed : ∀ g < 12, FixedAt z M g ∨ DirectAt z M g)
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidWeights z σ w)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (legA z * legB z * M) ≤ length γ := by
  have hzpos : 0 < z := by linarith only [h15]
  have hzIoo : z ∈ Ioo (0 : ℝ) 1 := ⟨hzpos,by linarith only [hz1]⟩
  have hsmall : legA z * legB z * s26Mass z ≤ 1 := by
    have hA : legA z ≤ 9/10 := by nlinarith only [h15, legA_sq hzIoo.2.le]
    have hB' : legB z ≤ 1/2 := by nlinarith only [hz1, legB_sq hzpos.le]
    have hAB := mul_le_mul hA hB' (legB_pos hzpos).le (by norm_num)
    have hn := mul_nonneg (legA_pos hzIoo.2).le (legB_pos hzpos).le
    exact (mul_le_mul_of_nonneg_left mass hn).trans (by linarith only [hAB])
  apply lower_of_groups_at h15 hz1
    ((mul_le_mul_of_nonneg_left hMZ
      (mul_nonneg (legA_pos hzIoo.2).le (legB_pos hzpos).le)).trans hsmall) fixed _ γ hγ he
  intro σ hs
  obtain ⟨w,hw⟩ := weights σ hs
  exact ⟨w,hw.at_mass hMZ⟩

/-- Reduction for the continuation with the extra forest. This theorem
alone makes no claim that the numerical certificates exist. -/
theorem solve_of_certificates {z : ℝ} (h15 : 1/5 ≤ z) (hz1 : z ≤ 1/4)
    (mass : s26Mass z ≤ 21/10) (fixed : Certified z)
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidWeights z σ w) :
    Solves z (zPath z) (totalLength z) := by
  have hzpos : 0 < z := by linarith
  have hzlt : z < 3/4 := by linarith
  have eq : optimum z = ENNReal.ofReal (totalLength z) := by
    have hlower : ∀ γ : Curve, Rectifiable γ → EscapesAt z γ →
        ENNReal.ofReal (totalLength z) ≤ length γ := by
      intro γ hγ he
      have hlen_eq : totalLength z = legA z * legB z * s26Mass z := by
        unfold s26Mass
        have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
        have hb0 : 0 < legB z := legB_pos hzpos
        rw [mul_div_cancel₀ _ (mul_pos ha0 hb0).ne']
      rw [hlen_eq]
      exact lower_of_groups h15 hz1 mass le_rfl (fun g hg => .inl (fixed g hg))
        weights γ hγ he
    apply le_antisymm (optimum_le h15 hz1)
    apply le_sInf
    rintro l ⟨γ, he, hr, rfl⟩
    exact hlower γ hr he
  exact of_attained hzpos (by linarith) (zPath_escapes h15 hz1)
    ((length_zPath hzpos hzlt).trans eq.symm) eq

end Bellman.RightPilot.Refined
