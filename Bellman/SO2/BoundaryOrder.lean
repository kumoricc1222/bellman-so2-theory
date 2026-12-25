import Mathlib.Data.List.Basic

/-!
# Orders obtained by removing the ends of a boundary list

After the first marked vertex is visited, the remaining cyclic list is
cut there. Each later visit removes one end. The enumeration covers every
order satisfying this combinatorial relation.
-/

namespace Bellman.SO2

inductive EndRemoval {α : Type*} : List α → List α → Prop where
  | nil : EndRemoval [] []
  | front (a : α) {xs ys : List α} : EndRemoval xs ys → EndRemoval (a::xs) (a::ys)
  | back (a : α) {xs ys : List α} : EndRemoval xs ys → EndRemoval (xs++[a]) (a::ys)

private def endRemovalOrdersAux {α : Type*} : ℕ → List α → List (List α)
  | _, [] => [[]]
  | 0, _::_ => []
  | n+1, a::xs => ((endRemovalOrdersAux n xs).map (a::·)) ++
      ((endRemovalOrdersAux n (a::xs).dropLast).map ((a::xs).getLastD a :: ·))

/-- Enumerate removal orders directly instead of searching all permutations. -/
def endRemovalOrders {α : Type*} (xs : List α) : List (List α) :=
  endRemovalOrdersAux xs.length xs

private theorem mem_endRemovalOrdersAux {α : Type*} {xs ys : List α} (h : EndRemoval xs ys)
    {n : ℕ} (hn : xs.length ≤ n) : ys ∈ endRemovalOrdersAux n xs := by
  induction h generalizing n with
  | nil => cases n <;> simp [endRemovalOrdersAux]
  | @front a xs ys _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [endRemovalOrdersAux]
      exact List.mem_append_left _ (List.mem_map_of_mem (ih (by simpa using hn)))
  | @back a xs ys _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      cases xs with
      | nil =>
        simp only [List.nil_append] at *
        rw [endRemovalOrdersAux]
        exact List.mem_append_left _ (List.mem_map_of_mem (ih (Nat.zero_le _)))
      | cons b xs =>
        have hlen : (b::xs).length ≤ n := by simpa using hn
        simp only [List.cons_append]
        rw [endRemovalOrdersAux]
        apply List.mem_append_right
        rw [show b :: (xs++[a]) = (b::xs)++[a] from rfl, List.dropLast_concat, List.getLastD_concat]
        exact List.mem_map_of_mem (ih hlen)

theorem EndRemoval.mem_orders {α : Type*} {xs ys : List α} (h : EndRemoval xs ys) :
    ys ∈ endRemovalOrders xs := mem_endRemovalOrdersAux h le_rfl

def CyclicEndRemoval {α : Type*} (cycle order : List α) : Prop :=
  ∃ left right a rest, cycle = left ++ a :: right ∧ order = a::rest ∧ EndRemoval (right++left) rest

private def visitStarts {α : Type*} (left : List α) : List α → List (List α)
  | [] => []
  | a::right => (endRemovalOrders (right++left)).map (a::·) ++ visitStarts (left++[a]) right

def cyclicEndRemovalOrders {α : Type*} (cycle : List α) : List (List α) := visitStarts [] cycle

private theorem mem_visitStarts {α : Type*} {a : α} {right rest : List α} (left pre : List α)
    (h : EndRemoval (right++(pre++left)) rest) :
    (a::rest) ∈ visitStarts pre (left++a::right) := by
  induction left generalizing pre with
  | nil =>
    simp only [List.nil_append, List.append_nil] at h ⊢
    exact List.mem_append_left _ (List.mem_map_of_mem h.mem_orders)
  | cons b bs ih =>
    simp only [List.cons_append, visitStarts]
    apply List.mem_append_right
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using h

theorem CyclicEndRemoval.mem_orders {α : Type*} {cycle order : List α} (h : CyclicEndRemoval cycle order) :
    order ∈ cyclicEndRemovalOrders cycle := by
  obtain ⟨left, right, a, rest, rfl, rfl, h⟩ := h
  exact mem_visitStarts left [] h

end Bellman.SO2
