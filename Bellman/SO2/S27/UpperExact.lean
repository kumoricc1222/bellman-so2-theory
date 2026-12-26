import Bellman.SO2.S27.OuterCuts
import Bellman.SO2.S27.ProperRowSound
import Bellman.SO2.S27.RadiusCheck

namespace Bellman.SO2.S27
open Set
open S29 (Mark)
open S29.Mark

private def oldLabel : Mark → Fin 25
  | F => 24
  | M => 12
  | T => 0
  | r => 15
  | s => 20
  | p => 3
  | q => 8

private theorem oldContactAssignment {z l q : ℝ} {xs : List ℂ} {A : S28.Anchors xs}
    {pt : Fin 25 → ℂ} (h : AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt)
    (hm : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first)
    (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last) :
    S28.ContactAssignment A z (pt ∘ oldLabel) := by
  refine ⟨hF,hM,hT,fun m => ⟨hm _,?_⟩⟩
  intro x hx
  have H (f : Fin 10) (j : Fin 3) :=
    (dot_le_support (List.finite_toSet xs).isCompact hx (forestDirection z (forestNormal z l q (cis A.angle) f) j)).trans_eq
      (h.1 f j).symm
  have hf : dot (cis A.angle) x ≤ dot (cis A.angle) (pt 24) := by
    have ht : dot (cis A.angle) (pt 24) = dot (cis A.angle) (pt 0) := h.2
    rw [ht]
    simpa [forestDirection,forestNormal,forestAngle,labelOf] using H 0 0
  cases m
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf] using H 0 0
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf,cis_pi] using H 1 2
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf] using H 0 1
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf,cis_pi] using H 1 0
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf] using H 0 2
  · simpa [oldLabel,S28.markDirection,forestDirection,forestNormal,forestAngle,labelOf,cis_pi] using H 1 1
  · simpa [oldLabel,S28.markDirection] using hf

private theorem core_times_or_bc (z : Icc (1/4 : ℝ) S28.e27)
    (hband : (z:ℝ) ∈ S28.parameterBand) {xs : List ℂ} (A : S28.Anchors xs)
    (pt : Fin 25 → ℂ) (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2
      (cis A.angle) {x | x ∈ xs} pt) (hmem : ∀ i, pt i ∈ xs)
    (hF : pt 24 = xs.get A.first) (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {m : ℝ} (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n)
    {Z : RationalInterval} (hz : Z.Contains (z:ℝ)) (w : S28.ForestWeights)
    (hchecked : w.check Z.lo Z.hi S28.bOrders = true)
    (hB : candidateMass z ≤ (w.mass : ℝ)) (hC : candidateMass z ≤ 2) :
    candidateMass z*m ≤ chainLength xs ∨
      (let v := fun i => xs.idxOf (pt i); v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8) := by
  let P := pt ∘ oldLabel
  have hbase : S28.ContactAssignment A z P := oldContactAssignment hpt hmem hF hM hT
  obtain ⟨order,hcy,hFM,hMT,ht,hL⟩ := S28.base_contacts_chronological hband hbase hn he hmin
  have hz0 : 0 ≤ (z:ℝ) := by linarith only [z.2.1]
  have hz1 : (z:ℝ) ≤ 1 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have h₁ := hfloor (cis A.angle) (norm_cis _)
  have h₂ := hfloor (-cis A.angle) (by simp)
  have classes := S28.anchor_order_classes hcy hFM hMT
  rw [List.append_assoc] at classes
  rcases List.mem_append.mp classes with ha | hbc
  · apply Or.inr
    have hidx : order.idxOf r < order.idxOf F ∧ order.idxOf s < order.idxOf F ∧
        order.idxOf M < order.idxOf p ∧ order.idxOf M < order.idxOf q := by
      have check : S28.aOrders.all (fun o => decide (o.idxOf r < o.idxOf F ∧
          o.idxOf s < o.idxOf F ∧ o.idxOf M < o.idxOf p ∧ o.idxOf M < o.idxOf q)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp check order ha)
    have hmem' (m : Mark) : m ∈ order := hcy.perm.mem_iff.mpr (by cases m <;> decide)
    exact ⟨time_le_of_idx ht (hmem' r) (hmem' F) hidx.1.le,
      time_le_of_idx ht (hmem' s) (hmem' F) hidx.2.1.le,
      time_le_of_idx ht (hmem' M) (hmem' p) hidx.2.2.1.le,
      time_le_of_idx ht (hmem' M) (hmem' q) hidx.2.2.2.le⟩
  · apply Or.inl
    rcases List.mem_append.mp hbc with hb | hc
    · exact (mul_le_mul_of_nonneg_right hB hm).trans
        ((S28.forest_mass_le_chain hz0 hz1 (norm_cis _) hbase.contacts hcy.perm hb hz.1 hz.2 hchecked h₁ h₂).trans hL)
    · exact (mul_le_mul_of_nonneg_right hC hm).trans
        ((S28.c_chain_lower hz0 hz1 (norm_cis _) hbase.contacts hcy.perm hc h₁ h₂).trans hL)

theorem meshOuterBoundAt_of_anyJ (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) {r : TransferBox} (hz : r.Z.Contains (z:ℝ))
    (htransfer : r.check = true) {count : ℕ} (hcount : 0 < count)
    (hchecked : properZonotopeCheckWith r count true = true)
    (v : Fin 25 → ℕ) : MeshOuterBoundAt z v := by
  obtain ⟨boxes,hp,hq,hboxes,hmid,hi,ht⟩ := r.properRow_sound_with z hz htransfer count true hchecked
  obtain ⟨k₀,hk₀⟩ := eventually_fine_mesh (entryAngle z (branchAngles z).1) (branchAngles z).2 count
  refine ⟨k₀,?_⟩
  intro k hk arc h n hn cut hcut
  have proper (H : (cut < v 24 ∧ (cut < v 15 ∨ cut < v 20)) ∨
      (v 12 ≤ cut ∧ (v 0 ≤ cut ∨ v 3 ≤ cut ∨ v 8 ≤ cut))) :=
    boxed_proper_cut_le z hcount hleft hp hq hboxes hmid true hi ht v arc hn h cut H
      (fun h => by cases h) (hk₀ k hk)
  rcases hcut with hF | hM
  · by_cases he : v 15 ≤ cut ∧ v 20 ≤ cut
    · exact initial_clean_mixed_cut_le z v arc cut hn h hF he.1 he.2
    · exact proper (Or.inl ⟨hF,by omega⟩)
  · by_cases he : cut < v 0 ∧ cut < v 3 ∧ cut < v 8
    · exact terminal_clean_mixed_cut_le z v arc cut hn h hM he.1 he.2.1 he.2.2
    · exact proper (Or.inr ⟨hM,by omega⟩)

/-- On a checked upper cell, all shortest traversals are handled by the
seven old contact orders or the two-arc certificate with no J-order restriction. -/
theorem exact_of_anyJ_row (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27) (hband : (z:ℝ) ∈ S28.parameterBand)
    {r : TransferBox} (hz : r.Z.Contains (z:ℝ)) (htransfer : r.check = true)
    (hlength : r.lengthCheck = true) {count : ℕ} (hcount : 0 < count)
    (hchecked : properZonotopeCheckWith r count true = true)
    (w : S28.ForestWeights) (hBC : w.check r.Z.lo r.Z.hi S28.bOrders = true)
    (hB : candidateMass z ≤ (w.mass : ℝ)) (hC : candidateMass z ≤ 2) :
    optimum z = length (candidate z) := by
  apply le_antisymm
  · exact sInf_le ⟨candidate z,candidate_escapes z,candidate_rectifiable z,rfl⟩
  apply le_sInf
  rintro l ⟨γ,he,hr,rfl⟩
  apply lower_of_finite_certificate z _ γ hr he
  intro xs hxs _ hm hfloor
  apply finite_lower_of_anchored z (r.lengthCheck_sound z hz htransfer hlength).le _ xs hxs hm hfloor
  intro poly A hn hext hmin m hm hf
  have hparam : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  obtain ⟨pt,order,hpt,hmem,hcy,hF,hM,hT,_,_,ht,_⟩ := atomic_contacts_chronological A hparam
    (branchAngles z).1 (branchAngles z).2 (branch_label_angles_sorted z hleft hright) hn hext hmin
  rcases core_times_or_bc z hband A pt hpt hmem hF hM hT hn hext hmin hm hf hz w hBC hB hC with hl | hcore
  · exact hl
  exact geometric_lower_of_outer z hleft A pt hn hext hmin hm hf hpt hcy hmem hF hM hT ht hcore
    (meshOuterBoundAt_of_anyJ z hleft hz htransfer hcount hchecked _)

end Bellman.SO2.S27
