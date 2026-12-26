import Bellman.SO2.S27.MeshGeometry
import Bellman.SO2.S27.MixedAlgebra

namespace Bellman.SO2.S27
open Set

private def entryCycle : List (Fin 6) := [0,1,2,3,4,5]

private theorem entry_time_le {order : List (Fin 6)}
    (hcy : CyclicEndRemoval entryCycle order) {t : Fin 6 → ℕ}
    (ht : order.Pairwise (fun a b => t a ≤ t b))
    (hg : t 2 ≤ t 5) (he : t 4 ≤ t 5) (hM : t 5 < t 1) (hT : t 5 < t 0) :
    t 3 ≤ t 5 := by
  have check : (cyclicEndRemovalOrders entryCycle).all (fun o => decide (
    o.idxOf 3 ≤ o.idxOf 2 ∨ o.idxOf 3 ≤ o.idxOf 4 ∨ o.idxOf 3 ≤ o.idxOf 5 ∨
    o.idxOf 1 ≤ o.idxOf 5 ∨ o.idxOf 0 ≤ o.idxOf 5 ∨
    o.idxOf 1 ≤ o.idxOf 2 ∨ o.idxOf 0 ≤ o.idxOf 2 ∨
    o.idxOf 1 ≤ o.idxOf 4 ∨ o.idxOf 0 ≤ o.idxOf 4)) = true := by decide +kernel
  have hm (i : Fin 6) : i ∈ order := hcy.perm.mem_iff.mpr (by fin_cases i <;> decide)
  have hle (i j : Fin 6) (h : order.idxOf i ≤ order.idxOf j) := time_le_of_idx ht (hm i) (hm j) h
  rcases of_decide_eq_true (List.all_eq_true.mp check order hcy.mem_orders) with
    h | h | h | h | h | h | h | h | h
  · exact (hle _ _ h).trans hg
  · exact (hle _ _ h).trans he
  · exact hle _ _ h
  all_goals have H := hle _ _ h; omega

/-- When the two endpoint contacts of the initial E arc occur by F,
each interior supporting vertex also occurs by F, including tied contacts. -/
theorem initial_E_support_not_late (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27)
    {xs : List ℂ} (A : S28.Anchors xs) (hn : xs.Nodup)
    (hext : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {pt : Fin 25 → ℂ}
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hmem : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first)
    (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (hg : xs.idxOf (pt 13) ≤ A.first.val) (he : xs.idxOf (pt 14) ≤ A.first.val)
    {α : ℝ} (hα : α ∈ Ioo (entryAngle z (branchAngles z).1) (branchAngles z).2)
    {x : ℂ} (hx : x ∈ xs)
    (hxs : SupportsOn {y | y ∈ xs} (cis (A.angle+(α+S28.theta z+Real.pi))) x) :
    xs.idxOf x ≤ A.first.val := by
  classical
  let l := (branchAngles z).1
  let p := entryAngle z l
  let q := (branchAngles z).2
  let θ := S28.theta z
  let φ := A.angle
  let S (i : Fin 25) := labelAngle θ p q i
  let ang : Fin 6 → ℝ := ![φ,φ+Real.pi,φ+S 13,φ+(α+θ+Real.pi),φ+S 14,φ+2*Real.pi]
  let P : Fin 6 → ℂ := ![pt 0,pt 12,pt 13,x,pt 14,pt 24]
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [hleft],by linarith only [hright,S28.e27_mem_Ioo.2]⟩
  have hs : StrictMono S := branch_label_angles_sorted z hleft hright
  have hsort : entryCycle.Pairwise (fun a b => ang a < ang b) := by
    have h1 := hs (show (12:Fin 25) < 13 by decide)
    have h2 := hs (show (14:Fin 25) < 24 by decide)
    have h3 : S 13 < α+θ+Real.pi := by
      change p+θ+Real.pi < α+θ+Real.pi
      linarith only [hα.1]
    have h4 : α+θ+Real.pi < S 14 := by
      change α+θ+Real.pi < q+θ+Real.pi
      linarith only [hα.2]
    change Real.pi < S 13 at h1
    change S 14 < 2*Real.pi at h2
    simp [entryCycle,ang,List.pairwise_cons]
    repeat' first | apply And.intro | linarith only [h1,h2,h3,h4,Real.pi_pos]
  have old (f : Fin 10) (j : Fin 3) :
      SupportsOn {y | y ∈ xs} (cis (φ+S (labelOf f j))) (pt (labelOf f j)) := by
    have hh := hpt.1 f j
    rw [direction_agrees_with_label hz,mul_comm,← cis_add] at hh
    intro y hy
    exact (dot_le_support (List.finite_toSet xs).isCompact hy _).trans_eq hh.symm
  have hdata (i : Fin 6) : P i ∈ xs ∧ SupportsOn {y | y ∈ xs} (cis (ang i)) (P i) := by
    fin_cases i
    · refine ⟨hmem 0,?_⟩
      simpa [ang,P,S,labelAngle,labelOf] using old 0 0
    · exact ⟨hmem 12,old 1 0⟩
    · exact ⟨hmem 13,old 6 2⟩
    · exact ⟨hx,hxs⟩
    · exact ⟨hmem 14,old 4 2⟩
    · refine ⟨hmem 24,?_⟩
      change SupportsOn {y | y ∈ xs} (cis (φ+2*Real.pi)) (pt 24)
      rw [cis_periodic,hF]
      intro y hy
      obtain ⟨j,rfl⟩ := List.get_of_mem hy
      exact A.first_max j
  obtain ⟨order,hcy,bs,ho,hbs⟩ := cyclic_weak_marked_traversal (first := (0:Fin 6)) (last := 5)
    (inner := [1,2,3,4]) hn hext hmin P ang (by rfl) rfl (fun i _ => hdata i) hsort (by
      change dot (Complex.I*cis A.angle) (pt 24) < dot (Complex.I*cis A.angle) (pt 0)
      rw [hF,hT]; exact A.tangential_lt)
  have hbs' : List.Forall₂ (fun ms y => ∀ i ∈ ms, P i = y)
      bs (xs.filter (fun y => decide (∃ i ∈ entryCycle, P i = y))) := by
    apply hbs.imp
    intro ms y h i hi
    exact of_decide_eq_true (List.mem_filter.mp (h.mem_iff.mp hi)).2
  obtain ⟨_,_,ht,htime,_⟩ := chronological_mark_times P (fun i => (hdata i).1) hn List.filter_sublist hbs' ho
  let t (i : Fin 6) := xs.idxOf (P i)
  have ht' : order.Pairwise (fun i j => t i ≤ t j) := by
    apply htime.imp
    intro a b hh
    simpa only [t,← ht a,← ht b] using hh
  have h24 : t 5 = A.first.val := by
    change xs.idxOf (pt 24) = _
    rw [hF,List.get_eq_getElem,List.idxOf_getElem hn]
  have h12 : t 1 = A.middle.val := by
    change xs.idxOf (pt 12) = _
    rw [hM,List.get_eq_getElem,List.idxOf_getElem hn]
  have h0 : t 0 = A.last.val := by
    change xs.idxOf (pt 0) = _
    rw [hT,List.get_eq_getElem,List.idxOf_getElem hn]
  have hf := entry_time_le hcy ht' (by rwa [h24]) (by rwa [h24])
    (by rw [h24,h12]; exact A.first_lt_middle)
    (by rw [h24,h0]; exact A.first_lt_middle.trans A.middle_lt_last)
  rwa [h24] at hf

/-- In the early E case the actual support mesh has zero transfer mass. -/
theorem transferMass_eq_zero_of_early_E (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27)
    {xs : List ℂ} (A : S28.Anchors xs) (hn : xs.Nodup)
    (hext : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {pt : Fin 25 → ℂ}
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hmem : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first)
    (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (hg : xs.idxOf (pt 13) ≤ A.first.val) (he : xs.idxOf (pt 14) ≤ A.first.val)
    {k : ℕ} (arc : ArcSource k → ℂ) (ha : ∀ u, arc u ∈ xs)
    (hs : ∀ i : Fin (k+1),
      let n := forestDirection z
        (meshNormal (entryAngle z (branchAngles z).1) (branchAngles z).2 (cis A.angle) 0 i) 2
      dot n (arc (0,i,2)) = support {x | x ∈ xs} n) :
    transferMass z (entryAngle z (branchAngles z).1) (branchAngles z).2 A.first.val
      (fun u => xs.idxOf (arc u)) = 0 := by
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [hleft],by linarith only [hright,S28.e27_mem_Ioo.2]⟩
  let p := entryAngle z (branchAngles z).1
  let q := (branchAngles z).2
  have h (i : Fin (k+1)) : xs.idxOf (arc (0,i,2)) ≤ A.first.val := by
    have hdir : forestDirection z (meshNormal p q (cis A.angle) 0 i) 2 =
        cis (A.angle+(meshMidpoint p q k i.val+S28.theta z+Real.pi)) :=
      slot_normal hz (meshMidpoint p q k i.val) A.angle 0 2
    have hf : dot (forestDirection z (meshNormal p q (cis A.angle) 0 i) 2) (arc (0,i,2)) =
        support {x | x ∈ xs} (forestDirection z (meshNormal p q (cis A.angle) 0 i) 2) := hs i
    rw [hdir] at hf
    apply initial_E_support_not_late z hleft hright A hn hext hmin hpt hmem hF hM hT hg he
      (meshMidpoint_mem (strict_branch_arc z hleft) k i) (ha _)
    intro y hy
    exact (dot_le_support (List.finite_toSet xs).isCompact hy _).trans_eq hf.symm
  unfold transferMass
  have hnone : (∑ i : Fin (k+1), S28.selectMass p q
      (fun i => decide (A.first.val < xs.idxOf (arc (0,i,2)))) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [S28.selectMass,not_lt.mpr (h i)]
  rw [hnone,mul_zero]

end Bellman.SO2.S27
