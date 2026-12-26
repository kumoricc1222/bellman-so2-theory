import Bellman.SO2.S27.Support
import Bellman.SO2.S27.GateBounds
import Bellman.SO2.FiniteLower
import Bellman.SO2.ExtremeTraversal
import Bellman.SO2.S28.Anchors
import Bellman.SO2.S29.GlobalLower

namespace Bellman.SO2.S27
open Set
open scoped ENNReal

theorem lower_of_finite_certificate (z : Icc (1/4 : ℝ) S28.e27)
    (hf : ∀ xs : List ℂ, xs ≠ [] → ∀ m : ℝ, 0 ≤ m →
      (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) →
      candidateMass z*m ≤ chainLength xs)
    (γ : Curve) (hr : Rectifiable γ) (he : EscapesAt z γ) :
    length (candidate z) ≤ length γ := by
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  rw [length_candidate,length_eq_radius_mul_mass]
  exact lower_of_finite_chains hz hf γ hr he

/-- A bound on anchored shortest traversals extends to arbitrary finite chains.
A flat hull has its separate zero-width bound. -/
theorem finite_lower_of_anchored (z : Icc (1/4 : ℝ) S28.e27)
    (hsmall : legA z*legB z*candidateMass z ≤ 1)
    (hA : ∀ {ys : List ℂ}, S28.Anchors ys → ys.Nodup →
      (∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ) →
      (∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws) → ∀ {m : ℝ}, 0 ≤ m →
      (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n) →
      candidateMass z*m ≤ chainLength ys)
    (xs : List ℂ) (hne : xs ≠ []) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs := by
  let K : Set ℂ := {x | x ∈ xs}
  obtain ⟨base,hn,he,hull,hbase,hmin⟩ := exists_shortest_extreme_traversal xs
  have hne' : base ≠ [] := by
    obtain ⟨x,rest,hxs⟩ := List.exists_cons_of_ne_nil hne
    have hx := subset_convexHull ℝ K (show x ∈ K by simp [K,hxs])
    intro hnil
    rw [← hull,hnil] at hx
    simp at hx
  obtain ⟨x,hx⟩ := Set.nonempty_def.mpr ((show {x | x ∈ base}.Nonempty by
    obtain ⟨u,us,h⟩ := List.exists_cons_of_ne_nil hne'
    exact ⟨u,by simp [h]⟩))
  have hsupport (n : ℂ) : support {y | y ∈ base} n = support K n := by
    rw [← support_convexHull_eq ((List.finite_toSet base).isCompact) ⟨x,hx⟩ n,
      hull,support_convexHull_eq ((List.finite_toSet xs).isCompact)]
    obtain ⟨p,ps,hxs⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨p,by simp [K,hxs]⟩
  have hs' (n : ℂ) (hu : ‖n‖ = 1) :
      m ≤ supportCost (legA z) (legB z) {y | y ∈ base} n := by
    simpa only [supportCost,hsupport] using hs n hu
  rcases S28.flat_or_oriented_anchors base hne' hn with hflat | ⟨ys,hy,⟨A⟩⟩
  · obtain ⟨p,hp,n,hu,hflat⟩ := hflat
    have hz0 : 0 ≤ (z : ℝ) := by linarith only [z.2.1]
    have hz1 : (z : ℝ) ≤ 1 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
    have h := (hs' n hu).trans (S29.supportCost_le_of_zero_width (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (legs_sq hz0 hz1) hp hu hflat)
    change m ≤ legA z * legB z * chainLength base at h
    rcases le_or_gt (candidateMass z) 0 with hM | hM
    · exact (mul_nonpos_of_nonpos_of_nonneg hM hm).trans (chainLength_nonneg xs)
    have h₁ := mul_le_mul_of_nonneg_left h hM.le
    have h₂ := mul_le_mul_of_nonneg_right hsmall (chainLength_nonneg base)
    exact (show candidateMass z * m ≤ chainLength base by nlinarith only [h₁,h₂]).trans hbase
  · have hL : chainLength ys = chainLength base := by
      rcases hy with rfl | rfl
      · rfl
      · exact chainLength_reverse _
    have hymem (x : ℂ) : x ∈ ys ↔ x ∈ base := by rcases hy with rfl | rfl <;> simp
    have hyeq : {x | x ∈ ys} = {x | x ∈ base} := Set.ext hymem
    have hyp : ys.Perm base := by
      rcases hy with rfl | rfl
      · exact .rfl
      · exact List.reverse_perm _
    have hm' : ∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws :=
      fun ws hp => hL.le.trans (hmin ws (hp.trans hyp))
    have hny : ys.Nodup := hn.perm hyp.symm
    have hey : ∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ := by
      rw [hyeq,hull,← he]
      exact fun _ hx => (hymem _).mp hx
    have hsy (n : ℂ) (hu : ‖n‖ = 1) :
        m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n := by rw [hyeq]; exact hs' n hu
    exact (hA A hny hey hm' hm hsy).trans (hL.le.trans hbase)

end Bellman.SO2.S27
