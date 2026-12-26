import Init.Data.List.Lemmas

namespace Bellman.SO2.S27.OrderCover

/-- The remaining positions are first, …, first + remaining - 1 modulo
the number of marks. The automaton records the projected-order constraints. -/
structure State where
  first : Nat
  remaining : Nat
  node : Nat
  live : List Nat
  deriving DecidableEq

structure Config where
  marks : Nat
  next : Nat → Nat → Option Nat
  accepts : Nat → Bool
  goodCut : Nat → Nat → Nat → Bool

def successors (c : Config) (s : State) : List State :=
  match s.remaining with
  | 0 => []
  | k + 1 =>
    let left := s.first
    let right := (left + k) % c.marks
    let choices := if k = 0 then [(left, left)] else
      [(left, (left + 1) % c.marks), (right, left)]
    choices.filterMap fun (mark, first) =>
      (c.next s.node mark).map fun node =>
        { first, remaining := k, node,
          live := s.live.filter (fun g => c.goodCut first k g) }

def initial (c : Config) (node : Nat) (groups : List Nat) : List State :=
  (List.range c.marks).filterMap fun mark =>
    (c.next node mark).map fun nextNode =>
      let first := (mark + 1) % c.marks
      let k := c.marks - 1
      { first, remaining := k, node := nextNode,
        live := groups.filter (fun g => c.goodCut first k g) }

def check (c : Config) (starts rows : List State) : Bool :=
  starts.all (fun s => decide (s ∈ rows)) &&
    rows.all (fun s => match s.remaining with
      | 0 => !c.accepts s.node || !s.live.isEmpty
      | _ + 1 => (successors c s).all (fun t => decide (t ∈ rows)))

inductive Run (c : Config) : State → List State → State → Prop
  | stop (s : State) : Run c s [] s
  | step {s t u : State} {cuts : List State} :
      t ∈ successors c s → Run c t cuts u → Run c s (t :: cuts) u

theorem mem_live_of_successor {c : Config} {s t : State} {g : Nat}
    (ht : t ∈ successors c s) (hg : g ∈ t.live) :
    g ∈ s.live ∧ c.goodCut t.first t.remaining g = true := by
  unfold successors at ht
  split at ht
  · simp at ht
  · obtain ⟨x, _, h⟩ := List.mem_filterMap.mp ht
    rcases x with ⟨mark, first⟩
    cases hn : c.next s.node mark with
    | none => simp [hn] at h
    | some nextNode =>
      simp [hn] at h
      subst t
      exact List.mem_filter.mp hg

theorem run_live {c : Config} {s u : State} {cuts : List State}
    (h : Run c s cuts u) {g : Nat} (hg : g ∈ u.live) :
    g ∈ s.live ∧ ∀ t ∈ cuts, c.goodCut t.first t.remaining g = true := by
  induction h with
  | stop s => simpa using hg
  | @step s t u cuts hst _ ih =>
    obtain ⟨hgt, hall⟩ := ih hg
    obtain ⟨hgs, hgood⟩ := mem_live_of_successor hst hgt
    refine ⟨hgs, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hgood
    · exact hall _ hx

theorem initial_live {c : Config} {node : Nat} {groups : List Nat}
    {s : State} {g : Nat} (hs : s ∈ initial c node groups) (hg : g ∈ s.live) :
    g ∈ groups ∧ c.goodCut s.first s.remaining g = true := by
  obtain ⟨mark, _, h⟩ := List.mem_filterMap.mp hs
  cases hn : c.next node mark with
  | none => simp [hn] at h
  | some nextNode =>
    simp [hn] at h
    subst s
    exact List.mem_filter.mp hg

theorem check_sound {c : Config} {node : Nat} {groups : List Nat} {rows : List State}
    {s u : State} {cuts : List State}
    (hc : check c (initial c node groups) rows = true)
    (hs : s ∈ initial c node groups) (hr : Run c s cuts u)
    (hu : u.remaining = 0) (ha : c.accepts u.node = true) :
    ∃ g ∈ groups, ∀ t ∈ s :: cuts, c.goodCut t.first t.remaining g = true := by
  have hc' :
      (initial c node groups).all (fun s => decide (s ∈ rows)) = true ∧
      rows.all (fun s => match s.remaining with
        | 0 => !c.accepts s.node || !s.live.isEmpty
        | _ + 1 => (successors c s).all (fun t => decide (t ∈ rows))) = true := by
    simpa only [check, Bool.and_eq_true] using hc
  have hsRow : s ∈ rows :=
    of_decide_eq_true (List.all_eq_true.mp hc'.1 s hs)
  have propagate {x y : State} {cs : List State} (h : Run c x cs y) :
      x ∈ rows → y ∈ rows := by
    induction h with
    | stop => exact id
    | @step x t y cs hxt _ ih =>
      intro hx
      have row := List.all_eq_true.mp hc'.2 x hx
      cases hz : x.remaining with
      | zero => exact (by simpa [successors, hz] using hxt : False).elim
      | succ k =>
        simp only [hz] at row
        exact ih (of_decide_eq_true (List.all_eq_true.mp row t hxt))
  have last := List.all_eq_true.mp hc'.2 u (propagate hr hsRow)
  cases hl : u.live with
  | nil => simp [hu, ha, hl] at last
  | cons g gs =>
    have hg : g ∈ u.live := by simp [hl]
    obtain ⟨hgs, hcuts⟩ := run_live hr hg
    obtain ⟨hgroups, hfirst⟩ := initial_live hs hgs
    refine ⟨g, hgroups, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hfirst
    · exact hcuts _ ht

end Bellman.SO2.S27.OrderCover

namespace Bellman.SO2.S27.OrderCover

private def compareState (a b : State) : Ordering :=
  (compare a.first b.first).then <| (compare a.remaining b.remaining).then <|
    (compare a.node b.node).then <| compare a.live b.live

private def hasState (rows : Array State) (v : State) (lo hi : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    if lo < hi then
      let i := (lo+hi)/2
      match rows[i]? with
      | none => false
      | some row => if row = v then true else
          if compareState v row = .lt then hasState rows v lo i k
          else hasState rows v (i+1) hi k
    else false

private theorem hasState_mem {rows : Array State} {v : State} {lo hi k : Nat}
    (h : hasState rows v lo hi k = true) : v ∈ rows.toList := by
  induction k generalizing lo hi with
  | zero => simp [hasState] at h
  | succ k ih =>
    unfold hasState at h
    split at h
    · dsimp only at h
      split at h
      · contradiction
      · rename_i row hrow
        split at h
        · rename_i hr
          have hv := Array.mem_of_getElem? hrow
          simpa only [hr, Array.mem_toList_iff] using hv
        · split at h <;> exact ih h
    · contradiction

/-- Check a closed table of states using searchable row indices. Soundness
needs only successful exact matches, so it does not rely on the row order. -/
def checkFast (c : Config) (starts : List State) (rows : Array State) : Bool :=
  starts.all (fun s => hasState rows s 0 rows.size 32) &&
    rows.toList.all (fun s => match s.remaining with
      | 0 => !c.accepts s.node || !s.live.isEmpty
      | _ + 1 => (successors c s).all
          (fun t => hasState rows t 0 rows.size 32))

/-- The initial-state and closure checks may be replayed in separate batches. -/
def checkInitial (rows : Array State) (starts : List State) : Bool :=
  starts.all (fun s => hasState rows s 0 rows.size 32)

def checkState (c : Config) (rows : Array State) (s : State) : Bool :=
  match s.remaining with
  | 0 => !c.accepts s.node || !s.live.isEmpty
  | _ + 1 => (successors c s).all (fun t => hasState rows t 0 rows.size 32)

theorem checkFast_eq (c : Config) (starts : List State) (rows : Array State) :
    checkFast c starts rows = (checkInitial rows starts && rows.toList.all (checkState c rows)) := rfl

theorem checkFast_sound {c : Config} {node : Nat} {groups : List Nat} {rows : Array State}
    {s u : State} {cuts : List State}
    (hc : checkFast c (initial c node groups) rows = true)
    (hs : s ∈ initial c node groups) (hr : Run c s cuts u)
    (hu : u.remaining = 0) (ha : c.accepts u.node = true) :
    ∃ g ∈ groups, ∀ t ∈ s :: cuts, c.goodCut t.first t.remaining g = true := by
  apply check_sound (rows := rows.toList) _ hs hr hu ha
  simp only [checkFast,Bool.and_eq_true] at hc
  rcases hc with ⟨h₁,h₂⟩
  rw [check,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun v hv =>
    decide_eq_true (hasState_mem (List.all_eq_true.mp h₁ v hv))), ?_⟩
  apply List.all_eq_true.mpr
  intro v hv
  have h := List.all_eq_true.mp h₂ v hv
  cases hvr : v.remaining with
  | zero => simpa only [hvr] using h
  | succ k =>
    simp only [hvr]
    simp only [hvr] at h
    exact List.all_eq_true.mpr (fun t ht =>
      decide_eq_true (hasState_mem (List.all_eq_true.mp h t ht)))

end Bellman.SO2.S27.OrderCover
