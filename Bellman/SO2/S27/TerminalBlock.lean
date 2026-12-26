import Bellman.SO2.MarkedChronology
import Bellman.SO2.S28.ArcVisitBarriers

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

namespace S27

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

end S27
end Bellman.SO2
