import Bellman.SO2.MarkedChronology
import Mathlib.Data.List.Nodup

namespace Bellman.Geometry

/-- Enumerate end removals, counting the final singleton only once. -/
def distinctEndOrders {α : Type*} : ℕ → List α → List (List α)
  | 0, [] => [[]]
  | 0, [a] => [[a]]
  | 0, _::_::_ => []
  | _+1, [] => [[]]
  | _+1, [a] => [[a]]
  | n+1, a::b::xs =>
      ((distinctEndOrders n (b::xs)).map (a::·)) ++
      ((distinctEndOrders n ((a::b::xs).dropLast)).map
        ((a::b::xs).getLast (by simp) ::·))

theorem distinctEndOrders_length {α : Type*} (n : ℕ) (xs : List α)
    (h : xs.length = n+1) : (distinctEndOrders n xs).length = 2^n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst xs
      rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => simp at h
      | cons b xs =>
        have h₁ : (b::xs).length = n+1 := by simp at h ⊢; omega
        have h₂ : ((a::b::xs).dropLast).length = n+1 := by
          rw [List.length_dropLast]
          simp at h ⊢
          omega
        simp only [distinctEndOrders, List.length_append, List.length_map]
        rw [ih _ h₁, ih _ h₂, Nat.pow_succ]
        omega


theorem distinctEndOrders_nodup {α : Type*} (n : ℕ) (xs : List α)
    (hl : xs.length = n+1) (hd : xs.Nodup) : (distinctEndOrders n xs).Nodup := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst xs
      simp [distinctEndOrders]
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      cases xs with
      | nil => simp at hl
      | cons b xs =>
        have h₁ : (b::xs).length = n+1 := by simp at hl ⊢; omega
        have h₂ : ((a::b::xs).dropLast).length = n+1 := by
          rw [List.length_dropLast]
          simp at hl ⊢
          omega
        have hd₁ := (List.nodup_cons.mp hd).2
        have hd₂ := (List.dropLast_sublist (a::b::xs)).nodup hd
        have hne : a ≠ (a::b::xs).getLast (by simp) := by
          rw [List.getLast_cons (by simp)]
          exact fun he => (List.nodup_cons.mp hd).1 (he ▸ List.getLast_mem (by simp))
        simp only [distinctEndOrders, List.nodup_append]
        refine ⟨(ih _ h₁ hd₁).map (fun _ _ h => List.cons.inj h |>.2),
          (ih _ h₂ hd₂).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
        rw [List.disjoint_left]
        intro l hl₁ hl₂
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hl₁
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hl₂
        exact hne (List.cons.inj (hu.trans hv.symm)).1

theorem distinctEndOrders_sound {α : Type*} (n : ℕ) (xs ys : List α)
    (hl : xs.length = n+1) (hm : ys ∈ distinctEndOrders n xs) :
    Bellman.SO2.EndRemoval xs ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst xs
      simp [distinctEndOrders] at hm
      subst ys
      exact .front a .nil
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      cases xs with
      | nil => simp at hl
      | cons b xs =>
        have h₁ : (b::xs).length = n+1 := by simp at hl ⊢; omega
        have h₂ : ((a::b::xs).dropLast).length = n+1 := by
          rw [List.length_dropLast]
          simp at hl ⊢
          omega
        simp only [distinctEndOrders, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact .front a (ih _ _ h₁ hu)
        · have hr := Bellman.SO2.EndRemoval.back ((a::b::xs).getLast (by simp))
              (ih _ _ h₂ hu)
          rw [List.dropLast_concat_getLast] at hr
          exact hr

theorem distinctEndOrders_complete {α : Type*} {xs ys : List α}
    (h : Bellman.SO2.EndRemoval xs ys) :
    ∀ n : ℕ, xs.length = n+1 → ys ∈ distinctEndOrders n xs := by
  induction h with
  | nil => intro n hn; simp at hn
  | @front a xs ys h ih =>
    intro n hn
    cases xs with
    | nil =>
      have hy : ys = [] := List.perm_nil.mp h.perm
      subst ys
      have : n = 0 := by simp at hn; omega
      subst n
      simp [distinctEndOrders]
    | cons b xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have hl : (b::xs).length = n+1 := by simp at hn ⊢; omega
        simp only [distinctEndOrders, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, ih n hl, rfl⟩
  | @back a xs ys h ih =>
    intro n hn
    cases xs with
    | nil =>
      have hy : ys = [] := List.perm_nil.mp h.perm
      subst ys
      have : n = 0 := by simp at hn; omega
      subst n
      simp [distinctEndOrders]
    | cons b xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have hl : (b::xs).length = n+1 := by simp at hn ⊢; omega
        have he : (b::xs ++ [a]).dropLast = b::xs := List.dropLast_concat
        have he' : (b::xs ++ [a]).getLast (by simp) = a := List.getLast_concat
        cases xs with
        | nil =>
          simp [distinctEndOrders] at *
          subst n
          subst ys
          simp [distinctEndOrders]
        | cons c xs =>
          simp only [List.cons_append, distinctEndOrders, List.mem_append, List.mem_map]
          right
          refine ⟨ys, ?_, ?_⟩
          · simpa only [← List.cons_append, he] using ih n hl
          · simp
end Bellman.Geometry
