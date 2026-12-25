import Bellman.SO2.SupportOrientation
import Bellman.SO2.BoundaryOrder

/-! From the one-sided remainder of a shortest path to removal from a
counterclockwise list of distinct boundary vertices. -/

namespace Bellman.SO2

open List
open scoped Convex

/-- Every increasing triple in the list has positive oriented area. -/
def OrientedBoundary (xs : List ℂ) : Prop :=
  ∀ ⦃a b c⦄, [a,b,c] <+ xs → 0 < sideOfChord a b c

theorem OrientedBoundary.of_sublist {xs ys : List ℂ}
    (h : OrientedBoundary ys) (hs : xs <+ ys) : OrientedBoundary xs :=
  fun {_ _ _} habc => h (habc.trans hs)

/-- Sorting distinct extreme points by a chosen supporting direction gives
a counterclockwise boundary enumeration, including non-unique supports. -/
theorem OrientedBoundary.of_sorted_supports {K : Set ℂ} {turn : ℝ}
    {xs : List (ℝ × ℂ)}
    (hangles : xs.Pairwise (fun u v => u.1 < v.1))
    (hwindow : ∀ u ∈ xs, turn < u.1 ∧ u.1 ≤ turn+2*Real.pi)
    (hn : (xs.map Prod.snd).Nodup)
    (he : ∀ u ∈ xs, u.2 ∈ K.extremePoints ℝ)
    (hmax : ∀ u ∈ xs, ∀ v ∈ K, dot (cis u.1) v ≤ dot (cis u.1) u.2) :
    OrientedBoundary (xs.map Prod.snd) := by
  intro a b c habc
  obtain ⟨ys, hys, hm⟩ := List.sublist_map_iff.mp habc
  obtain ⟨u, zs, rfl, rfl, hz⟩ := List.map_eq_cons_iff.mp hm.symm
  obtain ⟨v, ws, rfl, rfl, hw⟩ := List.map_eq_cons_iff.mp hz
  obtain ⟨w, ts, rfl, rfl, ht⟩ := List.map_eq_cons_iff.mp hw
  obtain rfl := List.map_eq_nil_iff.mp ht
  have hmemu : u ∈ xs := hys.subset (by simp)
  have hmemv : v ∈ xs := hys.subset (by simp)
  have hmemw : w ∈ xs := hys.subset (by simp)
  have hsorted := hangles.sublist hys
  have hnd := hn.sublist habc
  have hneq : u.2 ≠ v.2 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2 := by simpa [and_assoc] using hnd
  apply support_extreme_triple_ccw (he u hmemu) (he v hmemv) (he w hmemw)
    hneq.1 hneq.2.1 hneq.2.2 (List.rel_of_pairwise_cons hsorted (by simp))
    (List.rel_of_pairwise_cons hsorted.of_cons (by simp))
    (by linarith only [(hwindow u hmemu).1,(hwindow w hmemw).2])
    (hmax u hmemu) (hmax v hmemv) (hmax w hmemw)

private theorem side_cyclic (a b c : ℂ) : sideOfChord a b c = sideOfChord b c a := by
  simp [sideOfChord, dot, Complex.mul_re, Complex.mul_im]
  ring

private theorem side_swap (a b c : ℂ) : sideOfChord a b c = -sideOfChord a c b := by
  simp [sideOfChord, dot, Complex.mul_re, Complex.mul_im]
  ring

private theorem OrientedBoundary.last_to_first {a : ℂ} {xs : List ℂ} (h : OrientedBoundary (xs++[a])) :
    OrientedBoundary (a::xs) := by
  intro u v w huv
  rcases List.sublist_cons_iff.mp huv with huv | ⟨rest, hr, hvw⟩
  · exact h (huv.trans (List.sublist_append_left _ _))
  · simp only [List.cons.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    rw [side_cyclic]
    exact h (hvw.append (List.Sublist.refl [u]))

private theorem OrientedBoundary.first_to_last {a : ℂ} {xs : List ℂ} (h : OrientedBoundary (a::xs)) :
    OrientedBoundary (xs++[a]) := by
  intro u v w huv
  obtain ⟨left,right,he,hl,hr⟩ := List.sublist_append_iff.mp huv
  rcases List.sublist_cons_iff.mp hr with hnil | ⟨rest,rfl,hrest⟩
  · simp only [List.sublist_nil] at hnil
    have hl' : [u,v,w] <+ xs := by simpa only [he, hnil, List.append_nil] using hl
    exact h (hl'.cons a)
  · have hnil := List.sublist_nil.mp hrest
    subst rest
    have hw : w = a := by
      have hh := congrArg List.getLast? he
      simpa using hh
    subst w
    have hl' : [u,v] <+ xs := by
      have hh := congrArg List.dropLast he
      have hEq : [u,v] = left := by simpa [List.dropLast_concat] using hh
      rwa [hEq]
    rw [← side_cyclic]
    exact h (hl'.cons₂ a)

private theorem OrientedBoundary.rotate_append (left : List ℂ) {right : List ℂ}
    (h : OrientedBoundary (left++right)) : OrientedBoundary (right++left) := by
  induction left generalizing right with
  | nil => simpa using h
  | cons a left ih =>
    have ht : OrientedBoundary (left++(right++[a])) := by
      simpa only [← List.append_assoc] using h.first_to_last
    simpa only [List.append_assoc, List.singleton_append] using ih ht

/-- The side condition for every edge of a chronological traversal. -/
private def OneSideRemainder (xs : List ℂ) : Prop :=
  ∀ pre a b rest, xs = pre++a::b::rest →
    (∀ w ∈ rest, 0 < sideOfChord a b w) ∨ (∀ w ∈ rest, sideOfChord a b w < 0)

private theorem OneSideRemainder.tail {a : ℂ} {xs : List ℂ}
    (h : OneSideRemainder (a::xs)) : OneSideRemainder xs :=
  fun pre b c rest hxs => h (a::pre) b c rest (congrArg (a::·) hxs)

private theorem endRemoval_of_oneSide {a : ℂ} {xs ys : List ℂ}
    (hccw : OrientedBoundary (a::xs)) (hp : ys.Perm xs)
    (hside : OneSideRemainder (a::ys)) : EndRemoval xs ys := by
  induction ys generalizing a xs with
  | nil =>
    have hx := List.perm_nil.mp hp.symm
    subst xs
    exact .nil
  | cons b ys ih =>
    obtain ⟨l,r,hxs⟩ := List.append_of_mem (hp.mem_iff.mp (List.mem_cons_self (a := b)))
    subst xs
    have hrest : ys.Perm (l++r) := (List.perm_cons b).mp (hp.trans
      (List.perm_cons_append_cons b (List.Perm.refl (l++r))).symm)
    have hr : l = [] ∨ r = [] := by
      classical
      by_contra! hg
      obtain ⟨left,ll,rfl⟩ := List.exists_cons_of_ne_nil hg.1
      obtain ⟨right,rr,rfl⟩ := List.exists_cons_of_ne_nil hg.2
      have hleft : [a,left,b] <+ a::((left::ll)++b::right::rr) :=
        (((List.sublist_append_left [b] (right::rr)).trans
          (List.sublist_append_right ll (b::right::rr))).cons₂ left).cons₂ a
      have hright : [a,b,right] <+ a::((left::ll)++b::right::rr) :=
        (((List.Sublist.refl [b,right]).trans (List.sublist_append_left [b,right] rr)).trans
          (List.sublist_append_right (left::ll) (b::right::rr))).cons₂ a
      have hL := hccw hleft
      have hR := hccw hright
      have hbad := hside [] a b ys rfl
      rcases hbad with h | h
      · have hn := h left (hrest.mem_iff.mpr (by simp))
        rw [side_swap a b left] at hn
        linarith only [hn,hL]
      · exact (not_lt_of_ge hR.le) (h right (hrest.mem_iff.mpr (by simp)))
    rcases hr with rfl | rfl
    · simp only [List.nil_append] at hccw hrest ⊢
      exact .front b (ih (hccw.of_sublist (List.sublist_cons_self _ _)) hrest hside.tail)
    · simp only [List.append_nil] at hrest
      have hlast : OrientedBoundary (l++[b]) :=
        hccw.of_sublist (List.sublist_cons_self _ _)
      exact .back b (ih hlast.last_to_first hrest hside.tail)

/-- A shortest traversal of distinct extreme vertices satisfies the cyclic
end-removal relation for every counterclockwise enumeration of those vertices. -/
theorem cyclic_endRemoval_of_shortest {K : Set ℂ} (hK : Convex ℝ K)
    {boundary visit : List ℂ} (hccw : OrientedBoundary boundary)
    (hp : visit.Perm boundary) (hne : visit ≠ []) (hn : visit.Nodup)
    (he : ∀ x ∈ visit, x ∈ K.extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm visit → chainLength visit ≤ chainLength ys) :
    CyclicEndRemoval boundary visit := by
  obtain ⟨a,ys,rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨l,r,hlr⟩ := List.append_of_mem (hp.mem_iff.mp List.mem_cons_self)
  use l,r,a,ys,hlr,rfl
  have hrot : OrientedBoundary (a::(r++l)) := by
    rw [hlr] at hccw
    exact hccw.rotate_append l
  have hperm : ys.Perm (r++l) := (List.perm_cons a).mp (hp.trans
    (hlr ▸ (List.perm_append_comm : (l++a::r).Perm ((a::r)++l))))
  apply endRemoval_of_oneSide hrot hperm
  intro pre b c rest h
  rw [h] at he hn hmin
  have hnodup : (b::c::rest).Nodup :=
    hn.sublist (List.sublist_append_right _ _)
  have hb := (List.nodup_cons.mp hnodup).1
  have hc := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
  have hbc : b ≠ c := fun e => hb (by simp [e])
  apply shortest_extreme_remainder_one_side hK pre rest (he b (by simp)) (he c (by simp)) hbc
    (fun x hx => ⟨he x (by simp [hx]), fun e => hb (List.mem_cons_of_mem _ (e ▸ hx)),
      fun e => hc (by simpa [e] using hx)⟩) hmin

/-- Discarding unmarked vertices preserves removal from the two ends. -/
theorem EndRemoval.restrict {α : Type*} {boundary visit : List α}
    (h : EndRemoval boundary visit) (keep : α → Bool) :
    EndRemoval (boundary.filter keep) (visit.filter keep) := by
  induction h with
  | nil => exact .nil
  | front x h ih =>
    cases hx : keep x <;> simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, if_true]
    · exact ih
    · exact .front x ih
  | back x h ih =>
    cases hx : keep x <;>
      simp only [List.filter_append, List.filter_cons, List.filter_nil, hx,
        Bool.false_eq_true, if_false, if_true, List.append_nil]
    · exact ih
    · exact .back x ih

private theorem CyclicEndRemoval.first_to_last {α : Type*} {x : α} {xs visit : List α}
    (h : CyclicEndRemoval (x::xs) visit) : CyclicEndRemoval (xs++[x]) visit := by
  obtain ⟨l,r,a,rest,he,hov,hr⟩ := h
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨xs,[],x,rest,rfl,hov,by simpa using hr⟩
  | cons y l =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨l,r++[x],a,rest,by simp only [List.append_assoc, List.cons_append],hov,?_⟩
    simpa only [List.append_assoc, List.singleton_append] using hr

theorem CyclicEndRemoval.rotate_append {α : Type*} (left : List α) {right visit : List α}
    (h : CyclicEndRemoval (left++right) visit) : CyclicEndRemoval (right++left) visit := by
  induction left generalizing right with
  | nil => simpa using h
  | cons x left ih =>
    have hw : CyclicEndRemoval (left++(right++[x])) visit := by
      simpa only [← List.append_assoc] using h.first_to_last
    simpa only [List.append_assoc, List.singleton_append] using ih hw

theorem EndRemoval.cyclic {α : Type*} {xs ys : List α}
    (h : EndRemoval xs ys) (hne : ys ≠ []) : CyclicEndRemoval xs ys := by
  cases h with
  | nil => exact (hne rfl).elim
  | front a h => exact ⟨[],_,a,_,rfl,rfl,by simpa using h⟩
  | back a h => exact ⟨_,[],a,_,rfl,rfl,by simpa using h⟩

/-- Project the cyclic route to the nonempty list of marked vertices. The
first visited vertex is allowed to be unmarked. -/
theorem CyclicEndRemoval.restrict {α : Type*} {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (keep : α → Bool)
    (hne : visit.filter keep ≠ []) : CyclicEndRemoval (boundary.filter keep) (visit.filter keep) := by
  obtain ⟨l,r,a,rest,rfl,rfl,hr⟩ := h
  have hh := hr.restrict keep
  rw [List.filter_append] at hh ⊢
  cases ha : keep a
  · simp only [List.filter_cons, ha, Bool.false_eq_true, if_false] at hne ⊢
    exact (hh.cyclic hne).rotate_append (r.filter keep)
  · simp only [List.filter_cons, ha, if_true]
    exact ⟨l.filter keep,r.filter keep,a,rest.filter keep,rfl,rfl,hh⟩

private theorem EndRemoval.front_block {α : Type*} {xs ys : List α}
    (h : EndRemoval xs ys) (block : List α) : EndRemoval (block++xs) (block++ys) := by
  induction block with
  | nil => exact h
  | cons x block ih => exact .front x ih

private theorem EndRemoval.back_block {α : Type*} {xs ys : List α}
    (h : EndRemoval xs ys) (block : List α) : EndRemoval (xs++block) (block.reverse++ys) := by
  induction block using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton block x ih =>
    simpa only [List.append_assoc, List.reverse_append, List.reverse_singleton,
      List.singleton_append] using EndRemoval.back x ih

/-- Replace each vertex by its block of support labels. A vertex removed
from the back emits its labels in reverse boundary order. The labels of
each vertex remain consecutive in the resulting chronological ordering. -/
theorem EndRemoval.expand_blocks {α β : Type*} {boundary visit : List α}
    (h : EndRemoval boundary visit) (block : α → List β) :
    ∃ bs : List (List β),
      List.Forall₂ (fun marks v => marks.Perm (block v)) bs visit ∧
      EndRemoval (boundary.flatMap block) bs.flatten := by
  induction h with
  | nil => exact ⟨[],.nil,.nil⟩
  | front v h ih =>
    obtain ⟨bs,hbs,hr⟩ := ih
    exact ⟨block v::bs,.cons (List.Perm.refl _) hbs, hr.front_block _⟩
  | back v h ih =>
    obtain ⟨bs,hbs,hr⟩ := ih
    refine ⟨(block v).reverse::bs,.cons (List.reverse_perm _) hbs, ?_⟩
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatten_cons] using hr.back_block (block v)

/-- Expand a cyclic route into consecutive multi-mark visits. All unmarked
vertices can first be removed by `CyclicEndRemoval.restrict`. -/
theorem CyclicEndRemoval.expand_blocks {α β : Type*} {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) (block : α → List β)
    (hne : ∀ v ∈ visit, block v ≠ []) :
    ∃ bs : List (List β),
      List.Forall₂ (fun marks v => marks.Perm (block v)) bs visit ∧
      CyclicEndRemoval (boundary.flatMap block) bs.flatten := by
  obtain ⟨l,r,a,rest,rfl,rfl,hr⟩ := h
  obtain ⟨b,bt,ha⟩ := List.exists_cons_of_ne_nil (hne a (by simp))
  obtain ⟨bs,hbs,hremove⟩ := hr.expand_blocks block
  refine ⟨block a::bs,.cons (List.Perm.refl _) hbs,?_⟩
  refine ⟨l.flatMap block,bt++r.flatMap block,b,bt++bs.flatten,?_,?_,?_⟩
  · simp only [List.flatMap_append, List.flatMap_cons, ha, List.cons_append]
  · simp only [List.flatten_cons, ha, List.cons_append]
  · simpa only [List.flatMap_append, List.append_assoc] using hremove.front_block bt

/-- Fix the deletion sides before receiving any blocks.  Filtering any
subset of labels commutes with the resulting scan, including empty blocks. -/
theorem EndRemoval.uniform_scan {α β : Type*} {boundary visit : List α}
    (h : EndRemoval boundary visit) :
    ∃ scan : (α → List β) → List (List β),
      (∀ b, List.Forall₂ (fun ms v => ms.Perm (b v)) (scan b) visit ∧
        EndRemoval (boundary.flatMap b) (scan b).flatten) ∧
      ∀ b p, (scan b).flatten.filter p = (scan (fun v => (b v).filter p)).flatten := by
  induction h with
  | nil => exact ⟨fun _ => [], fun _ => ⟨.nil,.nil⟩, fun _ _ => rfl⟩
  | front a _ ih =>
    obtain ⟨s,hs,hf⟩ := ih
    refine ⟨fun b => b a :: s b, fun b => ⟨.cons (.refl _) (hs b).1,
      (hs b).2.front_block _⟩, ?_⟩
    intro b p
    simp only [List.flatten_cons, List.filter_append, hf]
  | back a _ ih =>
    obtain ⟨s,hs,hf⟩ := ih
    refine ⟨fun b => (b a).reverse :: s b, fun b => ⟨.cons (List.reverse_perm _) (hs b).1,
      ?_⟩, ?_⟩
    · simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatten_cons] using (hs b).2.back_block (b a)
    · intro b p
      simp only [List.flatten_cons, List.filter_append, List.filter_reverse, hf]

/-- The first vertex fixes a cut even if it is unmarked. A single choice
works for *all* refinements and all projections of the block data. -/
theorem CyclicEndRemoval.uniform_scan {α β : Type*} {boundary visit : List α}
    (h : CyclicEndRemoval boundary visit) :
    ∃ scan : (α → List β) → List (List β),
      (∀ b, List.Forall₂ (fun ms v => ms.Perm (b v)) (scan b) visit ∧
        (boundary.flatMap b ≠ [] → CyclicEndRemoval (boundary.flatMap b) (scan b).flatten)) ∧
      ∀ b p, (scan b).flatten.filter p = (scan (fun v => (b v).filter p)).flatten := by
  obtain ⟨l,r,a,rest,rfl,rfl,hr⟩ := h
  obtain ⟨s,hs,hf⟩ := hr.uniform_scan (β := β)
  refine ⟨fun b => b a :: s b, fun b => ⟨.cons (.refl _) (hs b).1, ?_⟩, ?_⟩
  · intro hn
    have hc := (hs b).2.front_block (b a)
    rw [List.flatMap_append, ← List.append_assoc] at hc
    have he : b a ++ (s b).flatten ≠ [] := by
      intro hnil
      have hnlen : ∀ {as bs : List β}, EndRemoval as bs → as.length = bs.length := by
        intro as bs h
        induction h <;> simp_all only [List.length_nil, List.length_cons, List.length_append,
          Nat.add_zero, Nat.zero_add]
      have hem : (b a ++ r.flatMap b) ++ l.flatMap b = [] :=
        List.length_eq_zero_iff.mp ((hnlen hc).trans (by rw [hnil]; rfl))
      apply hn
      simp only [List.flatMap_append, List.flatMap_cons, List.append_eq_nil_iff] at hem ⊢
      exact ⟨hem.2,hem.1⟩
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatten_cons] using
      CyclicEndRemoval.rotate_append (b a ++ r.flatMap b) (hc.cyclic he)
  · intro b p
    simp only [List.flatten_cons, List.filter_append, hf]

end Bellman.SO2
