import Bellman.SO2.MarkedChronology
import Bellman.SO2.FiniteBoundary
import Bellman.Calibration.Measure

namespace Bellman.SO2

/-- After any number of visits, the remaining labels form one interval in
the linear boundary cut at the first visited point. -/
theorem EndRemoval.drop_factor {α : Type*} {boundary order : List α}
    (h : EndRemoval boundary order) (j : ℕ) :
    ∃ pre block post, boundary = pre ++ block ++ post ∧ block.Perm (order.drop j) := by
  induction h generalizing j with
  | nil => exact ⟨[],[],[],rfl,by simp⟩
  | @front a xs ys h ih =>
    cases j with
    | zero => exact ⟨[],a::xs,[],by simp,by simpa using (h.perm.cons a).symm⟩
    | succ n =>
      obtain ⟨pre,block,post,heq,hp⟩ := ih n
      exact ⟨a::pre,block,post,by rw [heq]; rfl,hp⟩
  | @back a xs ys h ih =>
    cases j with
    | zero => exact ⟨[],xs++[a],[],by simp,by
        simpa using (EndRemoval.back a h).perm.symm⟩
    | succ n =>
      obtain ⟨pre,block,post,heq,hp⟩ := ih n
      exact ⟨pre,block,post++[a],by rw [heq,List.append_assoc],hp⟩

namespace Contour

private theorem filter_later_eq_drop {α : Type*} {xs : List α} (visit : α → ℕ) (j : ℕ)
    (h : xs.Pairwise (fun a b => visit a ≤ visit b)) :
    ∃ n, xs.filter (fun a => decide (j < visit a)) = xs.drop n := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | @cons a as hfirst _ ih =>
    by_cases ha : j < visit a
    · refine ⟨0,List.filter_eq_self.mpr (fun b hb => decide_eq_true ?_)⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact ha.trans_le (hfirst b hb)
    · obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,by simpa [ha] using hn⟩

/-- An actual terminal load from a chronological support list is a chord
of the accumulated force in cyclic boundary order. The removed labels
may share visit times. -/
theorem chronological_force_chord {α : Type*} {cycle order : List α}
    (hcy : CyclicEndRemoval cycle order) (visit : α → ℕ)
    (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (force : α → ℂ) {j : ℕ} (hfirst : ∃ a ∈ order, visit a ≤ j) :
    ∃ left right a pre block post,
      cycle = left ++ a :: right ∧ right ++ left = pre ++ block ++ post ∧
      ((order.filter fun a => decide (j < visit a)).map force).sum =
        ((pre++block).map force).sum - (pre.map force).sum := by
  obtain ⟨left,right,a,rest,hcycle,rfl,hend⟩ := hcy
  have hvisit : visit a ≤ j := by
    obtain ⟨b,hb,hbj⟩ := hfirst
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hbj
    · exact ((List.pairwise_cons.mp ht).1 _ hmem).trans hbj
  obtain ⟨n,hfilter⟩ := filter_later_eq_drop visit j (List.pairwise_cons.mp ht).2
  obtain ⟨pre,block,post,hbound,hperm⟩ := hend.drop_factor n
  refine ⟨left,right,a,pre,block,post,hcycle,hbound,?_⟩
  simp only [List.filter_cons,decide_eq_false (not_lt.mpr hvisit),Bool.false_eq_true,if_false,hfilter]
  rw [← (hperm.map force).sum_eq,List.map_append,List.sum_append]
  abel

end Contour
end Bellman.SO2

namespace Bellman.General
open Bellman.SO2 MeasureTheory

/-- Vertex block boundaries of the contour with vector density F. Integration stays
inside each block, so an atom split between two endpoints contributes to both. -/
noncomputable def G {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : α → Ω → ℂ) (l : List α) := (l.map (fun i => ∫ q, F i q ∂μ)).sum

theorem cut {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {cycle order : List α} (hc : CyclicEndRemoval cycle order) (F : α → Ω → ℂ)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ order.length) :
    ∃ left right a pre block post,
      cycle = left ++ a :: right ∧ right ++ left = pre ++ block ++ post ∧
      block.Perm (order.drop j) ∧
      G μ F (order.drop j) = G μ F (pre++block) - G μ F pre := by
  obtain ⟨left,right,a,rest,he,rfl,hr⟩ := hc
  cases j with
  | zero => omega
  | succ k =>
    obtain ⟨pre,block,post,hb,hp⟩ := hr.drop_factor k
    refine ⟨left,right,a,pre,block,post,he,hb,hp,?_⟩
    unfold G
    rw [List.drop_succ_cons,← (hp.map _).sum_eq,List.map_append,List.sum_append]
    abel

theorem tail_chord {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {cycle order : List α} (hc : CyclicEndRemoval cycle order) (F : α → Ω → ℂ)
    (balanced : G μ F order = 0) {j : ℕ} (hj : 0 < j) (hj' : j ≤ order.length)
    (bound : ∀ left right a pre block post, cycle = left ++ a :: right →
      right ++ left = pre ++ block ++ post → block.Perm (order.drop j) →
      ‖G μ F (pre++block) - G μ F pre‖ ≤ 1) :
    ‖G μ F (order.take j)‖ ≤ 1 := by
  obtain ⟨l,r,a,p,b,s,e,d,hp,eq⟩ := cut μ hc F hj hj'
  have h := bound l r a p b s e d hp
  rw [← eq] at h
  have add : G μ F (order.take j) + G μ F (order.drop j) = 0 := by
    unfold G at *
    rw [← List.sum_append,← List.map_append,List.take_append_drop,balanced]
  rw [eq_neg_of_add_eq_zero_left add,norm_neg]
  exact h

theorem actual_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (xs : List ℂ) (hx : xs ≠ []) (F : ℂ → Ω → ℂ) :
    ∃ visit cycle : List ℂ,
      visit.Nodup ∧ convexHull ℝ {x | x ∈ visit} = convexHull ℝ {x | x ∈ xs} ∧
      chainLength visit ≤ chainLength xs ∧ OrientedBoundary cycle ∧
      ∀ j, 0 < j → j ≤ visit.length →
      ∃ left right a pre block post,
        cycle = left ++ a :: right ∧ right ++ left = pre ++ block ++ post ∧
        block.Perm (visit.drop j) ∧
        G μ F (visit.drop j) = G μ F (pre++block) - G μ F pre := by
  obtain ⟨v,c,hn,_,he,hl,ho,hc⟩ := exists_cyclic_shortest_extreme_traversal xs hx
  exact ⟨v,c,hn,he,hl,ho,fun _ hj hj' => cut μ hc F hj hj'⟩
end Bellman.General

