import Bellman.RightPilot.Arc25.OrderData

/-! A finite transition certificate for the S25 extra22_1 prefix masks.

The 22 positions are in the historical cyclic order TAdpoWBvqJkMertCUysHhF.
The projected 19-label chronology puts FHUhsy before treMkJq (in order),
and that chain before TWdopv. The broad masks are the permitted prefix
masks, and the Boolean records whether a prefix left the first group.
The tables are checked for forward and backward closure by the kernel.
They do not assume that the resulting masks are historicalMasks.
-/
namespace Bellman.RightPilot.Arc25.Order

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev State := Nat × Bool
def full : Nat := 2^22 - 1
def canon (m : Nat) : Nat := min m (full ^^^ m)
def circular (m : Nat) : Bool :=
  let starts := m &&& (full ^^^ (((m <<< 1) &&& full) ||| (m >>> 21)))
  decide (m ≤ full) && ((starts &&& (starts - 1)) == 0)

def advance (s : State) (i : Fin 22) : Option State :=
  let m := s.1
  let n := m + 2^i.val
  if circular m && !(m.testBit i.val) &&
      ((m &&& (requiredMasks[i.val]!)) == requiredMasks[i.val]!) &&
      (m == 0 || m.testBit ((i.val + 21) % 22) || m.testBit ((i.val + 1) % 22)) &&
      (n == full || broadMasks.contains (canon n)) then
    some (n, s.2 || (n != full && !(baseMasks.contains (canon n))))
  else none

def run : State → List (Fin 22) → Option State
  | s, [] => some s
  | s, i :: is => (advance s i).bind fun t => run t is

private theorem forward_closed :
    ∀ s ∈ forward, ∀ i : Fin 22, ∀ t ∈ (advance s i).toList, t ∈ forward := by
  decide +kernel

private theorem backward_closed :
    ∀ t ∈ backward, ∀ i : Fin 22, ∀ b : Bool,
      advance (t.1 - 2^i.val, b) i = some t → (t.1 - 2^i.val, b) ∈ backward := by
  decide +kernel

theorem advance_fst {s t : State} {i : Fin 22}
    (h : advance s i = some t) : t.1 = s.1 + 2^i.val := by
  unfold advance at h
  dsimp only at h
  split at h
  · exact (congrArg Prod.fst (Option.some.inj h)).symm
  · contradiction

private theorem backward_prev {s t : State} {i : Fin 22}
    (ht : t ∈ backward) (h : advance s i = some t) : s ∈ backward := by
  have he : t.1 - 2^i.val = s.1 := by
    have := advance_fst h
    omega
  have hh := backward_closed t ht i s.2
  rw [he] at hh
  exact hh h

private theorem forward_run {s t : State} (xs : List (Fin 22))
    (hs : s ∈ forward) (h : run s xs = some t) : t ∈ forward := by
  induction xs generalizing s with
  | nil =>
    simpa [run] using (show s = t from Option.some.inj h) ▸ hs
  | cons i xs ih =>
    cases ha : advance s i with
    | none => simp [run, ha] at h
    | some u =>
      have hu : u ∈ forward := forward_closed s hs i u (by simp [ha])
      exact ih hu (by simpa [run, ha] using h)

private theorem backward_run {s : State} (xs : List (Fin 22))
    (h : run s xs = some (full, true)) : s ∈ backward := by
  induction xs generalizing s with
  | nil =>
    have hs : s = (full, true) := Option.some.inj h
    subst s
    decide +kernel
  | cons i xs ih =>
    cases ha : advance s i with
    | none => simp [run, ha] at h
    | some u =>
      have hu : u ∈ backward := ih (by simpa [run, ha] using h)
      exact backward_prev hu ha

theorem run_append (s : State) (xs ys : List (Fin 22)) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append, run]
    cases h : advance s i with
    | none => rfl
    | some t => simpa [h] using ih t

private theorem live_masks :
    ∀ s ∈ forward, s ∈ backward → s.1 = 0 ∨ s.1 = full ∨ canon s.1 ∈ historicalMasks := by
  decide +kernel

/-- Any prefix of a successful walk is trivial or has a historical mask.
The success condition checks all broad masks and requires a prefix outside
the first group. No historicalMasks membership is an input to the walk. -/
theorem prefix_mask {xs ys : List (Fin 22)} {s : State}
    (h : run (0, false) (xs ++ ys) = some (full, true))
    (hs : run (0, false) xs = some s) :
    s.1 = 0 ∨ s.1 = full ∨ canon s.1 ∈ historicalMasks := by
  have hf : (0, false) ∈ forward := by decide +kernel
  have hfw := forward_run xs hf hs
  have hy : run s ys = some (full, true) := by
    simpa [run_append, hs] using h
  exact live_masks s hfw (backward_run ys hy)

end Bellman.RightPilot.Arc25.Order
