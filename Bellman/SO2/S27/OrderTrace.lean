import Bellman.SO2.S27.OrderCover
import Bellman.SO2.MarkedChronology

/-! Relate the certified order automaton to the actual cyclic boundary strip.
Each retained state records exactly the unvisited label set. -/
namespace Bellman.SO2.S27.OrderCover

def strip (n first count : ℕ) : List ℕ :=
  (List.range count).map fun i => (first+i)%n

@[simp] theorem strip_length (n first count : ℕ) : (strip n first count).length = count := by
  simp [strip]

private theorem strip_front {n f : ℕ} (hf : f < n) (k : ℕ) :
    strip n f (k+1) = f :: strip n ((f+1)%n) k := by
  unfold strip
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [add_zero,Nat.mod_eq_of_lt hf,List.cons.injEq,true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.mod_add_mod]
  congr 1
  omega

private theorem strip_back (n f k : ℕ) :
    strip n f (k+1) = strip n f k ++ [(f+k)%n] := by
  simp [strip,List.range_succ,List.map_append]

def consume (c : Config) (node : ℕ) : List ℕ → Option ℕ
  | [] => some node
  | a::as => (c.next node a).bind fun t => consume c t as

private def followState (c : Config) (s : State) (first len node : ℕ) : State :=
  ⟨first,len,node,s.live.filter (fun g => c.goodCut first len g)⟩

private theorem followState_front {c : Config} {s : State} {k node : ℕ}
    (hs : s.remaining = k+1) (hh : c.next s.node s.first = some node) :
    let first := if k = 0 then s.first else (s.first+1)%c.marks
    followState c s first k node ∈ successors c s := by
  intro first
  unfold successors
  rw [hs]
  by_cases hk : k = 0
  · simp [hk,first,followState,hh]
  · simp [hk,first,followState,hh]

private theorem followState_back {c : Config} {s : State} {k node : ℕ}
    (hs : s.remaining = k+1) (hf : s.first < c.marks)
    (hh : c.next s.node ((s.first+k)%c.marks) = some node) :
    followState c s s.first k node ∈ successors c s := by
  unfold successors
  rw [hs]
  by_cases hk : k = 0
  · simp [hk,followState, Nat.mod_eq_of_lt hf] at hh ⊢
    exact hh
  · simp [hk,followState,hh]

/-- Following an end-removal order realizes every actual cut as a state of
the checker. A proof of `consume` asserts the order's finite control data. -/
theorem run_of_endRemoval {c : Config} {xs order : List ℕ}
    (h : EndRemoval xs order) {s : State} {node : ℕ} (hlist : xs = strip c.marks s.first s.remaining)
    (hf : s.first < c.marks) (hn : consume c s.node order = some node) :
    ∃ (cuts : List State) (u : State), Run c s cuts u ∧ u.remaining = 0 ∧ u.node = node ∧
      ∀ j ≤ order.length, ∃ t ∈ s::cuts,
        (strip c.marks t.first t.remaining).Perm (order.drop j) := by
  induction h generalizing s with
  | nil =>
    have hlen := congrArg List.length hlist
    simp only [List.length_nil,strip_length] at hlen
    have he : s.node = node := Option.some.inj hn
    refine ⟨[],s,Run.stop _,hlen.symm,he,?_⟩
    intro j _
    exact ⟨s,List.mem_cons_self,by simp [hlen.symm,strip]⟩
  | @front a xs ys h ih =>
    let k := xs.length
    have hs : s.remaining = k+1 := by
      have hlen := congrArg List.length hlist
      simpa only [List.length_cons,strip_length,k] using hlen.symm
    have hfront := hlist
    rw [hs,strip_front hf,List.cons.injEq] at hfront
    obtain ⟨ha,ht⟩ := hfront
    cases hnext : c.next s.node a with
    | none => simp [consume,hnext] at hn
    | some d =>
      have hconsume : consume c d ys = some node := by simpa [consume,hnext] using hn
      let f' := if k = 0 then s.first else (s.first+1)%c.marks
      let t := followState c s f' k d
      have htp : t ∈ successors c s := followState_front hs (ha ▸ hnext)
      have htf : t.first < c.marks := by
        change f' < c.marks
        by_cases hk : k = 0
        · simp [f',hk,hf]
        · simp only [f',hk,if_false]
          exact Nat.mod_lt _ (Nat.zero_lt_of_lt hf)
      have htl : xs = strip c.marks t.first t.remaining := by
        change xs = strip c.marks f' k
        by_cases hk : k = 0
        · rw [ht]
          simp [hk,strip]
        · simpa only [f',hk,if_false] using ht
      obtain ⟨trail,u,hr,hu,hd,hcuts⟩ := ih htl htf hconsume
      refine ⟨t::trail,u,Run.step htp hr,hu,hd,?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨s,List.mem_cons_self,by simpa only [←hlist,List.drop_zero] using
          (h.perm.cons a).symm⟩
      | succ j =>
        obtain ⟨state,hm,hsuf⟩ := hcuts j (by simpa using hj)
        exact ⟨state,List.mem_cons_of_mem _ hm,by simpa using hsuf⟩
  | @back a xs ys h ih =>
    let k := xs.length
    have hs : s.remaining = k+1 := by
      have hlen := congrArg List.length hlist
      simpa only [List.length_append,List.length_singleton,strip_length,k] using hlen.symm
    have hback := hlist
    rw [hs,strip_back] at hback
    have ht : xs = strip c.marks s.first k := by
      have hh := congrArg (List.take k) hback
      simpa [k,strip_length,List.take_append_of_le_length] using hh
    have ha : a = (s.first+k)%c.marks := by
      rw [ht,List.append_cancel_left_eq] at hback
      simpa only [List.cons.injEq,true_and,and_true] using hback
    cases hnext : c.next s.node a with
    | none => simp [consume,hnext] at hn
    | some d =>
      have hconsume : consume c d ys = some node := by simpa [consume,hnext] using hn
      let t := followState c s s.first k d
      have htp : t ∈ successors c s := followState_back hs hf (ha ▸ hnext)
      have htl : xs = strip c.marks t.first t.remaining := ht
      have htf : t.first < c.marks := hf
      have htn : consume c t.node ys = some node := hconsume
      obtain ⟨trail,u,hr,hu,hd,hcuts⟩ := ih htl htf htn
      refine ⟨t::trail,u,Run.step htp hr,hu,hd,?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨s,List.mem_cons_self,by simpa only [←hlist,List.drop_zero] using
          ((h.perm.cons a).trans (List.perm_append_singleton a xs).symm).symm⟩
      | succ j =>
        obtain ⟨state,hm,hsuf⟩ := hcuts j (by simpa using hj)
        exact ⟨state,List.mem_cons_of_mem _ hm,by simpa using hsuf⟩

end Bellman.SO2.S27.OrderCover

namespace Bellman.SO2.S27.OrderCover

private theorem rotated19 (a : Fin 19) :
    (List.range 19).drop (a.val+1) ++ (List.range 19).take a.val =
      strip 19 ((a.val+1)%19) 18 := by
  fin_cases a <;> decide +kernel

theorem run_of_cyclic19 {c : Config} (hc : c.marks = 19) (start : ℕ)
    (groups : List ℕ) {order : List ℕ} (h : CyclicEndRemoval (List.range 19) order)
    {node : ℕ} (hn : consume c start order = some node) :
    ∃ s ∈ initial c start groups, ∃ (cuts : List State) (u : State),
      Run c s cuts u ∧ u.remaining = 0 ∧ u.node = node ∧
      ∀ j, 0 < j → j ≤ order.length → ∃ t ∈ s::cuts,
        (strip c.marks t.first t.remaining).Perm (order.drop j) := by
  obtain ⟨left,right,a,rest,hcycle,rfl,hr⟩ := h
  have hindex : left.length < (List.range 19).length := by
    rw [hcycle,List.length_append,List.length_cons]
    omega
  have he : a = left.length := by
    have hget := congrArg (fun l : List ℕ => l[left.length]?) hcycle
    change (List.range 19)[left.length]? = (left++a::right)[left.length]? at hget
    rw [List.getElem?_eq_getElem hindex,List.getElem_range,
      List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero] at hget
    exact (Option.some.inj hget).symm
  have ha : a < 19 := by simpa [he] using hindex
  have hleft : (List.range 19).take a = left := by rw [he,hcycle,List.take_left]
  have hright : (List.range 19).drop (a+1) = right := by
    rw [he,hcycle,List.drop_append]
    rfl
  have hstrip : right++left = strip 19 ((a+1)%19) 18 := by
    simpa only [hleft,hright] using rotated19 ⟨a,ha⟩
  cases hx : c.next start a with
  | none => simp [consume,hx] at hn
  | some d =>
    let f := (a+1)%19
    let s : State := ⟨f,18,d,groups.filter (fun g => c.goodCut f 18 g)⟩
    have hs : s ∈ initial c start groups := by
      apply List.mem_filterMap.mpr
      refine ⟨a,by rwa [List.mem_range,hc],?_⟩
      simp [hx,hc,s,f]
    have ht : right++left = strip c.marks s.first s.remaining := by rwa [hc]
    have hf : s.first < c.marks := by rw [hc]; exact Nat.mod_lt _ (by decide)
    have hcont : consume c s.node rest = some node := by simpa [consume,hx,s] using hn
    obtain ⟨cuts,u,hu,hzero,hd,hcuts⟩ := run_of_endRemoval hr ht hf hcont
    refine ⟨s,hs,cuts,u,hu,hzero,hd,?_⟩
    intro j hj hlen
    cases j with
    | zero => omega
    | succ j => exact hcuts j (by simpa using hlen)

private theorem rotated25 (a : Fin 25) :
    (List.range 25).drop (a.val+1) ++ (List.range 25).take a.val =
      strip 25 ((a.val+1)%25) 24 := by
  fin_cases a <;> decide +kernel

theorem run_of_cyclic25 {c : Config} (hc : c.marks = 25) (start : ℕ)
    (groups : List ℕ) {order : List ℕ} (h : CyclicEndRemoval (List.range 25) order)
    {node : ℕ} (hn : consume c start order = some node) :
    ∃ s ∈ initial c start groups, ∃ (cuts : List State) (u : State),
      Run c s cuts u ∧ u.remaining = 0 ∧ u.node = node ∧
      ∀ j, 0 < j → j ≤ order.length → ∃ t ∈ s::cuts,
        (strip c.marks t.first t.remaining).Perm (order.drop j) := by
  obtain ⟨left,right,a,rest,hcycle,rfl,hr⟩ := h
  have hindex : left.length < (List.range 25).length := by
    rw [hcycle,List.length_append,List.length_cons]
    omega
  have he : a = left.length := by
    have hget := congrArg (fun l : List ℕ => l[left.length]?) hcycle
    change (List.range 25)[left.length]? = (left++a::right)[left.length]? at hget
    rw [List.getElem?_eq_getElem hindex,List.getElem_range,
      List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero] at hget
    exact (Option.some.inj hget).symm
  have ha : a < 25 := by simpa [he] using hindex
  have hleft : (List.range 25).take a = left := by rw [he,hcycle,List.take_left]
  have hright : (List.range 25).drop (a+1) = right := by
    rw [he,hcycle,List.drop_append]
    rfl
  have hstrip : right++left = strip 25 ((a+1)%25) 24 := by
    simpa only [hleft,hright] using rotated25 ⟨a,ha⟩
  cases hx : c.next start a with
  | none => simp [consume,hx] at hn
  | some d =>
    let f := (a+1)%25
    let s : State := ⟨f,24,d,groups.filter (fun g => c.goodCut f 24 g)⟩
    have hs : s ∈ initial c start groups := by
      apply List.mem_filterMap.mpr
      refine ⟨a,by rwa [List.mem_range,hc],?_⟩
      simp [hx,hc,s,f]
    have ht : right++left = strip c.marks s.first s.remaining := by rwa [hc]
    have hf : s.first < c.marks := by rw [hc]; exact Nat.mod_lt _ (by decide)
    have hcont : consume c s.node rest = some node := by simpa [consume,hx,s] using hn
    obtain ⟨cuts,u,hu,hzero,hd,hcuts⟩ := run_of_endRemoval hr ht hf hcont
    refine ⟨s,hs,cuts,u,hu,hzero,hd,?_⟩
    intro j hj hlen
    cases j with
    | zero => omega
    | succ j => exact hcuts j (by simpa using hlen)

end Bellman.SO2.S27.OrderCover
