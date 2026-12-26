import Bellman.SO2.S27.OuterCuts
import Bellman.SO2.S27.ProperRowSound
import Bellman.SO2.S27.ZeroLateEntry

namespace Bellman.SO2.S27
open Set

/-- In the zero-transfer case only the unshifted terminal zonotope is needed. -/
def zeroTransferCheck (r : TransferBox) (count : ℕ) : Bool :=
  match properLegBox r with
  | none => false
  | some b =>
    let bins := r.properBinsWith count
    midpointsGood bins && b.checkSide bins true true && b.checkSideMode bins false true true

theorem zero_transfer_outer (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27) {r : TransferBox}
    (hr : r.Z.Contains (z:ℝ)) (ht : r.check = true)
    {c : ℕ} (hc : 0 < c) (hcheck : zeroTransferCheck r c = true)
    {xs : List ℂ} (A : S28.Anchors xs) (pt : Fin 25 → ℂ)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hmem : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first) (hM : pt 12 = xs.get A.middle)
    (hT : pt 0 = xs.get A.last)
    (hg : xs.idxOf (pt 13) ≤ xs.idxOf (pt 24)) (hearly : xs.idxOf (pt 14) ≤ xs.idxOf (pt 24)) :
    SupportedOuterBoundAt z A (fun i => xs.idxOf (pt i)) := by
  simp only [TransferBox.check,Bool.and_eq_true_iff] at ht
  have hu : r.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp ht.1.1.1.1 with hbox | hbox
    · exact rootBoxCheck_sound z hr hbox
    · exact sharpRootCheck_sound z hr hbox
  have ha := r.angles.check_sound z hr hu ht.1.1.1.2
  let bins := r.properBinsWith c
  have hp : (bins.lo:ℝ) ≤ entryAngle z (branchAngles z).1 := by
    have hθ := ha.1.2
    have hl := ha.2.1.2
    dsimp only [bins,TransferBox.properBinsWith,TransferBox.properBins,entryAngle]
    unfold S28.theta at hθ
    push_cast
    linarith only [hθ,hl]
  cases hb : properLegBox r with
  | none => simp [zeroTransferCheck,hb] at hcheck
  | some b =>
    simp only [zeroTransferCheck,hb,Bool.and_eq_true_iff] at hcheck
    have hboxes := properLegBox_sound z hr hu hb
    have hvF : xs.idxOf (pt 24) = A.first.val := by rw [hF,List.get_eq_getElem,List.idxOf_getElem hn]
    obtain ⟨k₀,hk₀⟩ := eventually_fine_mesh (entryAngle z (branchAngles z).1) (branchAngles z).2 c
    refine ⟨k₀,?_⟩
    intro k hk points hm hs arc hw cut hside
    let v := fun i => xs.idxOf (pt i)
    have hzero : transferMass z (entryAngle z (branchAngles z).1) (branchAngles z).2 (v 24) arc = 0 := by
      change transferMass _ _ _ (xs.idxOf (pt 24)) _ = 0
      rw [hvF]
      exact transferMass_eq_zero_of_early_E z hleft hright A hn he hmin hpt hmem hF hM hT
        (hg.trans_eq hvF) (hearly.trans_eq hvF) points hm (fun i => hs 0 i 2)
    have proper (h : (cut < v 24 ∧ (cut < v 15 ∨ cut < v 20)) ∨
        (v 12 ≤ cut ∧ (v 0 ≤ cut ∨ v 3 ≤ cut ∨ v 8 ≤ cut))) :=
      boxed_proper_cut_mode z (r := bins) hc hleft hp ha.2.2.2 hboxes hcheck.1.1 true true
        hcheck.1.2 hcheck.2 v arc (norm_cis A.angle) hw cut h (fun h => by cases h)
        (fun _ => hzero) (hk₀ k hk)
    rcases hside with hFcut | hMcut
    · by_cases h : v 15 ≤ cut ∧ v 20 ≤ cut
      · exact initial_clean_mixed_cut_le z v arc cut (norm_cis _) hw hFcut h.1 h.2
      · exact proper (Or.inl ⟨hFcut,by omega⟩)
    · by_cases h : cut < v 0 ∧ cut < v 3 ∧ cut < v 8
      · exact terminal_clean_mixed_cut_le z v arc cut (norm_cis _) hw hMcut h.1 h.2.1 h.2.2
      · exact proper (Or.inr ⟨hMcut,by omega⟩)

end Bellman.SO2.S27
