import Mathlib.Data.List.Basic

namespace Bellman.Geometry

/-- Along a boundary arc from an unvisited vertex to a visited one,
there is a consecutive unvisited-to-visited edge. -/
theorem exists_transition {α : Type*} (visited : α → Bool) (a b : α) (mid : List α)
    (ha : visited a = false) (hb : visited b = true) :
    ∃ pre x y post, a :: (mid ++ [b]) = pre ++ x :: y :: post ∧
      visited x = false ∧ visited y = true := by
  induction mid generalizing a with
  | nil => exact ⟨[], a, b, [], rfl, ha, hb⟩
  | cons c mid ih =>
    cases hc : visited c with
    | true => exact ⟨[], a, c, mid ++ [b], rfl, ha, hc⟩
    | false =>
      obtain ⟨pre,x,y,post,he,hx,hy⟩ := ih c hc
      exact ⟨a::pre,x,y,post,congrArg (List.cons a) he,hx,hy⟩

/-- A vertex lies on one side of a split prefix exactly when its label
survives the corresponding filter. -/
theorem prefix_filter {α : Type*} (p : α → Bool) (pre post : List α) :
    (pre ++ post).filter p = pre.filter p ++ post.filter p := List.filter_append ..

end Bellman.Geometry
