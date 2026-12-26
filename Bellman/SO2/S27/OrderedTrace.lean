import Bellman.SO2.S27.LowOrderTrace

namespace Bellman.SO2.S27.LowOrderCover
open OrderCover FiniteGateFirstCell

private def phaseNext (p : ℕ) (a : Fin 25) : Option ℕ :=
  if a = 24 then (if p = 0 then some 1 else none)
  else if a = 12 then (if p = 1 then some 2 else none)
  else if a = 0 then (if p = 2 then some 3 else none) else some p

private def goodStep (flag seenJ : Bool) (stage : ℕ) (a : Fin 25) : Bool :=
  flag && !(decide (a = 15 ∨ a = 20) && decide (0 < stage)) &&
    !(decide (a = 3 ∨ a = 8) && decide (stage < 2)) &&
    !(decide (a = 0 ∨ a = 3 ∨ a = 8) && !seenJ)

private def nodeOf (p : ℕ) (j g : Bool) : ℕ :=
  4*p + (if j then 2 else 0) + (if g then 1 else 0)

@[simp] private theorem nodeOf_phase (p : ℕ) (j g : Bool) : nodeOf p j g / 4 = p := by
  cases j <;> cases g <;> simp [nodeOf] <;> omega

@[simp] private theorem nodeOf_j (p : ℕ) (j g : Bool) : (nodeOf p j g).testBit 1 = j := by
  rw [Nat.testBit_succ (nodeOf p j g) 0,Nat.testBit_zero]
  cases j <;> cases g <;> simp only [nodeOf,if_true,if_false,Bool.false_eq_true,Bool.true_eq,decide_eq_false_iff_not,decide_eq_true_eq] <;> omega

@[simp] private theorem nodeOf_good (p : ℕ) (j g : Bool) : (nodeOf p j g).testBit 0 = g := by
  cases j <;> cases g <;> simp [nodeOf] <;> omega

private theorem next_eq (n i : ℕ) : next n i =
    (phaseNext (n/4) (mark19 i)).map (fun p =>
      nodeOf p (n.testBit 1 || decide (mark19 i = 9))
        (goodStep (n.testBit 0) (n.testBit 1) p (mark19 i))) := by
  by_cases hF : mark19 i = 24
  · by_cases hp : n/4 = 0 <;> simp [next,phaseNext,hF,hp,nodeOf,goodStep]
  by_cases hM : mark19 i = 12
  · by_cases hp : n/4 = 1 <;> simp [next,phaseNext,hF,hM,hp,nodeOf,goodStep]
  by_cases hT : mark19 i = 0
  · by_cases hp : n/4 = 2 <;> simp [next,phaseNext,hF,hM,hT,hp,nodeOf,goodStep]
  simp [next,phaseNext,hF,hM,hT,nodeOf,goodStep]

private theorem config_next (n i : ℕ) : config.next n i = next n i := rfl

private theorem phaseNext_flags {p p' : ℕ} {a : Fin 25}
    (h : phaseNext p a = some p') :
    (0 < p' ↔ 0 < p ∨ a = 24) ∧ (2 ≤ p' ↔ 2 ≤ p ∨ a = 12) := by
  unfold phaseNext at h
  split at h
  · split at h
    · simp_all <;> omega
    · contradiction
  · split at h
    · split at h
      · simp_all <;> omega
      · contradiction
    · split at h
      · split at h
        · simp_all <;> omega
        · contradiction
      · simp_all

private theorem goodStep_rules {flag seenJ : Bool} {p : ℕ} {a : Fin 25}
    (h : goodStep flag seenJ p a = true) : flag = true ∧
    (a = 15 ∨ a = 20 → ¬ 0 < p) ∧ (a = 3 ∨ a = 8 → 2 ≤ p) ∧
    (a = 0 ∨ a = 3 ∨ a = 8 → seenJ = true) := by
  simp only [goodStep,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_false_iff_not,not_lt,Bool.not_eq_false'] at h
  obtain ⟨⟨⟨hf,hF⟩,hM⟩,hJ⟩ := h
  exact ⟨hf,fun ha => Nat.not_lt.mpr (hF.resolve_left (fun hh => hh ha)),
    fun ha => hM.resolve_left (fun hh => hh ha),fun ha => hJ.resolve_left (fun hh => hh ha)⟩

private theorem consume_append (n : ℕ) (xs ys : List ℕ) :
    consume config n (xs++ys) = (consume config n xs).bind (fun d => consume config d ys) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,consume]
    cases config.next n a <;> simp [ih]

private theorem consume_last {n d : ℕ} {xs : List ℕ}
    (h : consume config n xs = some d) (hd : d.testBit 0 = true) : n.testBit 0 = true := by
  induction xs generalizing n with
  | nil => exact Option.some.inj h ▸ hd
  | cons a as ih =>
    simp only [consume,config_next,next_eq] at h
    cases hp : phaseNext (n/4) (mark19 a) with
    | none => simp [hp] at h
    | some p =>
      simp only [hp,Option.map,Option.bind] at h
      have hh := ih h
      rw [nodeOf_good] at hh
      exact (goodStep_rules hh).1

private theorem seen_prefix {xs : List ℕ} {d : ℕ}
    (h : consume config start xs = some d) :
    (0 < d/4 ↔ (24 : Fin 25) ∈ xs.map mark19) ∧
    (2 ≤ d/4 ↔ (12 : Fin 25) ∈ xs.map mark19) ∧
    (d.testBit 1 = true ↔ (9 : Fin 25) ∈ xs.map mark19) := by
  induction xs using List.reverseRecOn generalizing d with
  | nil =>
    have he : d = start := (Option.some.inj h).symm
    subst d
    decide
  | append_singleton xs a ih =>
    rw [consume_append] at h
    cases hs : consume config start xs with
    | none => simp [hs] at h
    | some e =>
      have hh := ih hs
      simp only [hs,Option.bind_some,consume,config_next,next_eq] at h
      cases hp : phaseNext (e/4) (mark19 a) with
      | none => simp [hp] at h
      | some p =>
        simp only [hp,Option.map,Option.bind,Option.some.injEq] at h
        rw [← h,nodeOf_phase,nodeOf_j]
        obtain ⟨hF,hM⟩ := phaseNext_flags hp
        simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
          hF,hM,hh.1,hh.2.1,hh.2.2,Bool.or_eq_true_iff,decide_eq_true_eq]
        exact ⟨or_congr Iff.rfl eq_comm,or_congr Iff.rfl eq_comm,or_congr Iff.rfl eq_comm⟩

private theorem project_append (xs ys : List (Fin 25)) : project (xs++ys) = project xs++project ys := by
  simp [project,List.filter_append,List.map_append]

private theorem decode_project (xs : List (Fin 25)) :
    (project xs).map mark19 = xs.filter (fun a => decide (a ∈ alphabet19)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (project ([a]++xs)).map mark19 = _
    rw [project_append,List.map_append,ih]
    by_cases ha : a ∈ alphabet19 <;> simp [project,ha,mark19_encode]

/-- Each accepted continuous-order mark obeys the precedence rules at its
actual position in the full 25-label traversal. -/
theorem ordered_step {pre post : List (Fin 25)} {a : Fin 25} (ha : a ∈ alphabet19) {d : ℕ}
    (h : consume config start (project (pre++a::post)) = some d) (hd : d.testBit 0 = true) :
    (a = 15 ∨ a = 20 → (24 : Fin 25) ∉ pre) ∧
    (a = 3 ∨ a = 8 → (12 : Fin 25) ∈ pre) ∧
    (a = 0 ∨ a = 3 ∨ a = 8 → (9 : Fin 25) ∈ pre) := by
  rw [project_append,consume_append] at h
  cases hpre : consume config start (project pre) with
  | none => simp [hpre] at h
  | some n =>
    have hs := seen_prefix hpre
    have hcon : project (a::post) = encode a :: project post := by simp [project,ha]
    simp only [hpre,Option.bind_some,hcon,consume,config_next,next_eq,mark19_encode ha] at h
    cases hp : phaseNext (n/4) a with
    | none => simp [hp] at h
    | some p =>
      simp only [hp,Option.map,Option.bind] at h
      have hg := consume_last h hd
      rw [nodeOf_good] at hg
      obtain ⟨_,hF,hM,hJ⟩ := goodStep_rules hg
      obtain ⟨hpF,hpM⟩ := phaseNext_flags hp
      simp only [decode_project,List.mem_filter,decide_eq_true_eq] at hs
      have aF : (24 : Fin 25) ∈ alphabet19 := by decide
      have aM : (12 : Fin 25) ∈ alphabet19 := by decide
      have aJ : (9 : Fin 25) ∈ alphabet19 := by decide
      simp only [aF,aM,aJ,and_true] at hs
      refine ⟨fun ea hf => hF ea (hpF.mpr (Or.inl (hs.1.mpr hf))),?_,fun ea => hs.2.2.mp (hJ ea)⟩
      intro ea
      have hn : a ≠ 12 := by rcases ea with rfl | rfl <;> decide
      exact hs.2.1.mp ((hpM.mp (hM ea)).resolve_right hn)


/-- Convert the ordered flag into weak comparisons of actual support
visits. Strict comparisons live only in the 25-label ordering. -/
theorem ordered_times {order : List (Fin 25)}
    (hcy : CyclicEndRemoval (List.finRange 25) order) {d : ℕ}
    (h : consume config start (project order) = some d) (hd : d.testBit 0 = true)
    (visit : Fin 25 → ℕ) (ht : order.Pairwise (fun a b => visit a ≤ visit b)) :
    (visit 15 ≤ visit 24 ∧ visit 20 ≤ visit 24 ∧ visit 12 ≤ visit 3 ∧ visit 12 ≤ visit 8) ∧
    (visit 9 ≤ visit 0 ∧ visit 9 ≤ visit 3 ∧ visit 9 ≤ visit 8) := by
  have hm (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange _)
  have before {a b : Fin 25} (hkeep : a ∈ alphabet19)
      (require : ∀ (pre post : List (Fin 25)),
        consume config start (project (pre++a::post)) = some d → b ∈ pre) :
      visit b ≤ visit a := by
    obtain ⟨pre,post,hord⟩ := List.mem_iff_append.mp (hm a)
    have ho := require pre post (hord ▸ h)
    have ht' := hord ▸ ht
    rw [List.pairwise_append] at ht'
    exact ht'.2.2 b ho a (by simp)
  have after {a : Fin 25} (hkeep : a ∈ alphabet19) (hne : a ≠ 24)
      (require : ∀ (pre post : List (Fin 25)),
        consume config start (project (pre++a::post)) = some d → (24:Fin 25) ∉ pre) :
      visit a ≤ visit 24 := by
    obtain ⟨pre,post,hord⟩ := List.mem_iff_append.mp (hm a)
    have ho := require pre post (hord ▸ h)
    have hf := hm 24
    rw [hord,List.mem_append,List.mem_cons] at hf
    have hf' := (hf.resolve_left ho).resolve_left (ne_comm.mp hne)
    have ht' := hord ▸ ht
    rw [List.pairwise_append,List.pairwise_cons] at ht'
    exact ht'.2.1.1 24 hf'
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact after (by decide) (by decide) (fun _ _ h => (ordered_step (by decide) h hd).1 (Or.inl rfl))
  · exact after (by decide) (by decide) (fun _ _ h => (ordered_step (by decide) h hd).1 (Or.inr rfl))
  · exact before (by decide) (fun _ _ h => (ordered_step (by decide) h hd).2.1 (Or.inl rfl))
  · exact before (by decide) (fun _ _ h => (ordered_step (by decide) h hd).2.1 (Or.inr rfl))
  · exact before (by decide) (fun _ _ h => (ordered_step (by decide) h hd).2.2 (Or.inl rfl))
  · exact before (by decide) (fun _ _ h => (ordered_step (by decide) h hd).2.2 (Or.inr (Or.inl rfl)))
  · exact before (by decide) (fun _ _ h => (ordered_step (by decide) h hd).2.2 (Or.inr (Or.inr rfl)))

end Bellman.SO2.S27.LowOrderCover
