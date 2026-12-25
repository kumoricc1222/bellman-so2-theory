import Bellman.SO2.GeometricBoundaryOrder
import Bellman.SO2.MarkedChronology

open Bellman.SO2
namespace Bellman.Geometry

/-- In the circular order F,P,M,T, if F is visited before M and
M before T, P must already have been visited by M. -/
theorem four_chain_time {α : Type*} (f p m t : α) (v : List α)
    (_hn : ([f,p,m,t] : List α).Nodup) (h : CyclicEndRemoval [f,p,m,t] v) (time : α → ℕ)
    (hs : v.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) :
    time p ≤ time m := by
  classical
  have hv := h.mem_orders
  change v ∈ [[f,p,m,t],[f,p,m,t],[f,p,t,m],[f,p,t,m],[f,t,p,m],[f,t,p,m],[f,t,m,p],[f,t,m,p],[p,m,t,f],[p,m,t,f],[p,m,f,t],[p,m,f,t],[p,f,m,t],[p,f,m,t],[p,f,t,m],[p,f,t,m],[m,t,f,p],[m,t,f,p],[m,t,p,f],[m,t,p,f],[m,p,t,f],[m,p,t,f],[m,p,f,t],[m,p,f,t],[t,f,p,m],[t,f,p,m],[t,f,m,p],[t,f,m,p],[t,m,f,p],[t,m,f,p],[t,m,p,f],[t,m,p,f]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst v; simp at hs; omega

/-- The complementary chain has the opposite time bound. -/
theorem four_chain_time_left {α : Type*} (f p m t : α) (v : List α)
    (_hn : ([f,m,p,t] : List α).Nodup) (h : CyclicEndRemoval [f,m,p,t] v)
    (time : α → ℕ) (hs : v.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) :
    time m ≤ time p := by
  classical
  have hv := h.mem_orders
  change v ∈ [[f,m,p,t],[f,m,p,t],[f,m,t,p],[f,m,t,p],[f,t,m,p],[f,t,m,p],[f,t,p,m],[f,t,p,m],[m,p,t,f],[m,p,t,f],[m,p,f,t],[m,p,f,t],[m,f,p,t],[m,f,p,t],[m,f,t,p],[m,f,t,p],[p,t,f,m],[p,t,f,m],[p,t,m,f],[p,t,m,f],[p,m,t,f],[p,m,t,f],[p,m,f,t],[p,m,f,t],[t,f,m,p],[t,f,m,p],[t,f,p,m],[t,f,p,m],[t,p,f,m],[t,p,f,m],[t,p,m,f],[t,p,m,f]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst v; simp at hs; omega

/-- Projecting the boundary and the visit to four marked vertices
preserves the time order. The first arc is the one from F to M avoiding T. -/
theorem chain_time_of_projection {α : Type*} {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (keep : α → Bool)
    (f p m t : α) (hp : boundary.filter keep = [f,p,m,t])
    (hn : ([f,p,m,t] : List α).Nodup) (time : α → ℕ)
    (hs : visit.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) : time p ≤ time m := by
  classical
  have he : (visit.filter keep) ≠ [] := by
    have hm : f ∈ visit.filter keep := (h.perm.filter keep).mem_iff.mpr (by rw [hp]; simp)
    exact List.ne_nil_of_mem hm
  exact four_chain_time f p m t _ hn (hp ▸ h.restrict keep he) time
    (hs.filter _) hf ht

/-- The arc from M to T avoiding F is visited no earlier than M. -/
theorem chain_time_left_of_projection {α : Type*} {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (keep : α → Bool)
    (f p m t : α) (hp : boundary.filter keep = [f,m,p,t])
    (hn : ([f,m,p,t] : List α).Nodup) (time : α → ℕ)
    (hs : visit.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) : time m ≤ time p := by
  classical
  have he : (visit.filter keep) ≠ [] := by
    have hm : f ∈ visit.filter keep := (h.perm.filter keep).mem_iff.mpr (by rw [hp]; simp)
    exact List.ne_nil_of_mem hm
  exact four_chain_time_left f p m t _ hn (hp ▸ h.restrict keep he) time
    (hs.filter _) hf ht

/-- Filtering a repetition-free boundary to the labels of a sublist
recovers precisely that sublist in its original order. -/
theorem filter_sublist_labels {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : List.Sublist xs ys) (hn : ys.Nodup) :
    ys.filter (fun a => decide (a ∈ xs)) = xs := by
  induction h with
  | slnil => rfl
  | @cons xs ys a h ih =>
    have ha : a ∉ xs := fun ha => (List.nodup_cons.mp hn).1 (h.subset ha)
    simpa [ha] using ih (List.nodup_cons.mp hn).2
  | @cons₂ xs ys a h ih =>
    have ha : a ∉ ys := (List.nodup_cons.mp hn).1
    have he : ys.filter (fun x => decide (x ∈ a :: xs)) =
        ys.filter (fun x => decide (x ∈ xs)) := by
      apply List.filter_congr
      intro x hx
      have hx' : x ≠ a := fun e => ha (e ▸ hx)
      simp [hx']
    simp only [List.filter_cons, List.mem_cons_self, decide_true, if_true]
    rw [he, ih (List.nodup_cons.mp hn).2]

/-- The boundary may start at any point. Rotating it to start at F
turns an ordered arc into the sublist required here. -/
theorem chain_time_of_sublist {α : Type*} [DecidableEq α] {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (hb : boundary.Nodup)
    (f p m t : α) (hp : List.Sublist [f,p,m,t] boundary)
    (time : α → ℕ) (hs : visit.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) : time p ≤ time m := by
  classical
  have hn : ([f,p,m,t] : List α).Nodup := hp.nodup hb
  exact chain_time_of_projection h (fun a => decide (a ∈ [f,p,m,t])) f p m t
    (filter_sublist_labels hp hb) hn time hs hf ht

theorem chain_time_left_of_sublist {α : Type*} [DecidableEq α] {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (hb : boundary.Nodup)
    (f p m t : α) (hp : List.Sublist [f,m,p,t] boundary)
    (time : α → ℕ) (hs : visit.Pairwise (fun a b => time a ≤ time b))
    (hf : time f < time m) (ht : time m < time t) : time m ≤ time p := by
  classical
  have hn : ([f,m,p,t] : List α).Nodup := hp.nodup hb
  exact chain_time_left_of_projection h (fun a => decide (a ∈ [f,m,p,t])) f p m t
    (filter_sublist_labels hp hb) hn time hs hf ht

end Bellman.Geometry




