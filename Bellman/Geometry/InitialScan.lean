import Bellman.SO2.GeometricBoundaryOrder

namespace Bellman.SO2

private theorem initial_right {β : Type*} {xs ys : List β}
    (h : EndRemoval xs ys) (b : List β) : EndRemoval (xs++b) (b.reverse++ys) := by
  induction b using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton b x ih =>
    simpa only [List.append_assoc, List.reverse_append, List.reverse_singleton,
      List.singleton_append] using EndRemoval.back x ih

private theorem initial_left {β : Type*} {xs ys : List β}
    (h : EndRemoval xs ys) (b : List β) : EndRemoval (b++xs) (b++ys) := by
  induction b with
  | nil => exact h
  | cons x b ih => exact .front x ih

private theorem nonempty_visit {α : Type*} {xs ys : List α}
    (h : EndRemoval xs ys) (ne : xs ≠ []) : ys ≠ [] := by
  cases h <;> simp_all

/-- Choose the first block's scanning direction before specifying any of
the markings. The rest is independent even of this initial choice. -/
theorem CyclicEndRemoval.initial_scan {α β : Type*} {boundary rest : List α} {v : α}
    (h : CyclicEndRemoval boundary (v::rest)) :
    ∃ scan : (α → List β) → List (List β),
      (∀ b, List.Forall₂ (fun ms w => ms.Perm (b w)) (scan b) rest ∧
        (boundary.flatMap b ≠ [] →
          CyclicEndRemoval (boundary.flatMap b) (b v ++ (scan b).flatten) ∧
          CyclicEndRemoval (boundary.flatMap b) ((b v).reverse ++ (scan b).flatten))) ∧
      ∀ b p, (scan b).flatten.filter p = (scan (fun w => (b w).filter p)).flatten := by
  obtain ⟨l,r,a,t,rfl,eq,hr⟩ := h
  cases eq
  obtain ⟨s,hs,hf⟩ := hr.uniform_scan (β := β)
  refine ⟨s,fun b => ⟨(hs b).1,?_⟩,hf⟩
  intro hn
  have f := initial_left (hs b).2 (b v)
  have g := initial_right (hs b).2 (b v)
  simp only [List.flatMap_append,List.flatMap_cons,ne_eq,List.append_eq_nil_iff] at hn
  rw [List.flatMap_append,← List.append_assoc] at f
  rw [List.flatMap_append,List.append_assoc] at g
  have nf := nonempty_visit f (by intro z; simp only [List.append_eq_nil_iff] at z; tauto)
  have ng := nonempty_visit g (by intro z; simp only [List.append_eq_nil_iff] at z; tauto)
  constructor
  · simpa only [List.flatMap_append,List.flatMap_cons] using
      CyclicEndRemoval.rotate_append (b v ++ r.flatMap b) (f.cyclic nf)
  · simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using
      CyclicEndRemoval.rotate_append (r.flatMap b) (g.cyclic ng)
end Bellman.SO2
