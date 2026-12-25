import Bellman.Triangle.Coherent
import Bellman.Geometry.Interleave
import Bellman.Geometry.Markers

open Bellman.SO2
namespace Bellman.General

/-- Membership in the expanded list is exactly membership in the original
mark list at a visited vertex. -/
theorem mem_expanded_blocks {α β : Type*} [DecidableEq β]
    (point : α → β) (marks : List α) {bs : List (List α)} {visit : List β}
    (h : List.Forall₂ (fun ms v => ms.Perm (marks.filter (fun i => decide (point i = v))))
      bs visit) (i : α) :
    i ∈ bs.flatten ↔ i ∈ marks ∧ point i ∈ visit := by
  induction h with
  | nil => simp
  | @cons ms v bs vs hm h ih =>
    simp only [List.flatten_cons, List.mem_append, hm.mem_iff, List.mem_filter,
      decide_eq_true_eq, List.mem_cons, ih]
    tauto

/-- Split the expanded list at a true vertex cut. Every mark in the
resulting prefix belongs to a completed whole block, including repeated
contacts at a single vertex. Empty blocks are allowed. -/
theorem whole_block_prefix {α β : Type*} [DecidableEq β]
    (point : α → β) (marks : List α) (u v : List β) (bs : List (List α))
    (h : List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
      bs (u++v)) :
    ∃ pre post, bs = pre++post ∧
      (∀ i, i ∈ pre.flatten ↔ i ∈ marks ∧ point i ∈ u) ∧
      (∀ i, i ∈ post.flatten ↔ i ∈ marks ∧ point i ∈ v) := by
  induction u generalizing bs with
  | nil =>
    exact ⟨[],bs,rfl,by simp,fun i => by simpa using mem_expanded_blocks point marks h i⟩
  | cons x u ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      cases h with
      | cons hb ht =>
        obtain ⟨pre,post,hp,hpre,hpost⟩ := ih bs ht
        refine ⟨b::pre,post,by simp [hp],?_,hpost⟩
        intro i
        simp only [List.flatten_cons, List.mem_append, hb.mem_iff, List.mem_filter,
          decide_eq_true_eq, hpre, List.mem_cons]
        tauto
/-- With distinct marks, the whole-block membership statement is a
permutation statement. It therefore preserves sums of arbitrary forces. -/
theorem whole_block_prefix_perm {α β : Type*} [DecidableEq β]
    (point : α → β) (marks : List α) (u v : List β) (bs : List (List α))
    (h : List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
      bs (u++v)) (hm : marks.Nodup) (hn : bs.flatten.Nodup) :
    ∃ pre post, bs = pre++post ∧
      pre.flatten.Perm (marks.filter (fun i => decide (point i ∈ u))) ∧
      post.flatten.Perm (marks.filter (fun i => decide (point i ∈ v))) := by
  classical
  obtain ⟨pre,post,hb,hp,hq⟩ := whole_block_prefix point marks u v bs h
  have he : bs.flatten = pre.flatten ++ post.flatten := by rw [hb, List.flatten_append]
  have hn' : (pre.flatten ++ post.flatten).Nodup := he ▸ hn
  obtain ⟨hnp,hnq,_⟩ := List.nodup_append.mp hn'
  refine ⟨pre,post,hb,?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup hnp (hm.filter _)).mpr
    intro i
    simpa only [List.mem_filter, decide_eq_true_eq] using hp i
  · apply (List.perm_ext_iff_of_nodup hnq (hm.filter _)).mpr
    intro i
    simpa only [List.mem_filter, decide_eq_true_eq] using hq i

/-- A legal cyclic expansion of a nodup mark list supplies the
non-repetition hypothesis for the whole-block cut. -/
theorem cyclic_whole_block_prefix {α β : Type*} [DecidableEq β]
    (point : α → β) (marks : List α) (u v : List β) (bs : List (List α))
    (h : List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
      bs (u++v)) (hm : marks.Nodup) (hc : CyclicEndRemoval marks bs.flatten) :
    ∃ pre post, bs = pre++post ∧
      pre.flatten.Perm (marks.filter (fun i => decide (point i ∈ u))) ∧
      post.flatten.Perm (marks.filter (fun i => decide (point i ∈ v))) :=
  whole_block_prefix_perm point marks u v bs h hm (hc.perm.nodup_iff.mpr hm)

/-- At a shared edge normal, false and true denote the first and second
support endpoints. Free labels allow a monotone endpoint choice precisely
when the fixed labels do not require a second endpoint before a first. -/
theorem monotone_endpoint_choice {ι : Type*} [LinearOrder ι] (fixed : ι → Option Bool)
    (compat : ∀ i j, i ≤ j → fixed i = some true → fixed j = some false → False) :
    ∃ choice : ι → Bool,
      (∀ i j, i ≤ j → choice i = true → choice j = true) ∧
      ∀ i b, fixed i = some b → choice i = b := by
  classical
  let choice := fun i => decide (∃ j, j ≤ i ∧ fixed j = some true)
  refine ⟨choice,?_,?_⟩
  · intro i j hij hi
    apply decide_eq_true
    obtain ⟨k,hk,hk'⟩ := of_decide_eq_true hi
    exact ⟨k,hk.trans hij,hk'⟩
  · intro i b hi
    cases b with
    | true =>
      exact decide_eq_true ⟨i,le_rfl,hi⟩
    | false =>
      cases e : choice i with
      | false => rfl
      | true =>
        obtain ⟨j,hj,hj'⟩ := of_decide_eq_true e
        exact (compat j i hj hj' hi).elim

/-- The absence of a backwards fixed pair is also necessary. -/
theorem endpoint_choice_compatible {ι : Type*} [LinearOrder ι] (fixed : ι → Option Bool)
    (choice : ι → Bool)
    (mono : ∀ i j, i ≤ j → choice i = true → choice j = true)
    (extendsFixed : ∀ i b, fixed i = some b → choice i = b) :
    ∀ i j, i ≤ j → fixed i = some true → fixed j = some false → False := by
  intro i j hij hi hj
  have h := mono i j hij (extendsFixed i true hi)
  rw [extendsFixed j false hj] at h
  cases h

/-- Every block carries marks at one genuine visit time, so strict
vertex-time barriers survive expansion while ties remain weak. -/
theorem expanded_time_sorted {α β : Type*} [DecidableEq β]
    (point : α → β) (marks : List α) (time : β → ℕ)
    {bs : List (List α)} {visit : List β}
    (h : List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
      bs visit)
    (hs : visit.Pairwise (fun x y => time x ≤ time y)) :
    bs.flatten.Pairwise (fun i j => time (point i) ≤ time (point j)) := by
  induction h with
  | nil => simp
  | @cons ms x bs vs hm h ih =>
    obtain ⟨hx,hvs⟩ := List.pairwise_cons.mp hs
    have eq : ∀ i ∈ ms, point i = x := by
      intro i hi
      have hi' := (hm.mem_iff.mp hi)
      exact of_decide_eq_true (List.mem_filter.mp hi').2
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list (fun i hi j hj => by rw [eq i hi,eq j hj]),
      ih hvs,?_⟩
    intro i hi j hj
    rw [eq i hi]
    exact hx _ ((mem_expanded_blocks point marks h j).mp hj).2

end Bellman.General




