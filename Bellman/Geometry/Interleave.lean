import Mathlib.Data.List.Sort

namespace Bellman.Geometry
variable {α κ : Type*} [LinearOrder κ]

/-- A compatible common subsequence suffices. No prior order on the
labels of a tied position is assumed. Sorting only uses the geometric key. -/
theorem interleave (key : α → κ) (p q : α → Bool) (xs ys : List α)
    (xp : ∀ a ∈ xs, p a = true) (yq : ∀ a ∈ ys, q a = true)
    (sx : xs.Pairwise (fun a b => key a ≤ key b))
    (sy : ys.Pairwise (fun a b => key a ≤ key b))
    (agree : xs.filter q = ys.filter p) :
    ∃ zs : List α, zs.filter p = xs ∧ zs.filter q = ys ∧
      zs.Pairwise (fun a b => key a ≤ key b) ∧ ∀ a ∈ zs, a ∈ xs ∨ a ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    exact ⟨ys, agree.symm, List.filter_eq_self.mpr yq, sy, fun _ h => .inr h⟩
  | cons x xs ix =>
    obtain ⟨px,xp'⟩ := List.forall_mem_cons.mp xp
    obtain ⟨hx,sx'⟩ := List.pairwise_cons.mp sx
    induction ys with
    | nil => exact ⟨x::xs, List.filter_eq_self.mpr xp, agree, List.Pairwise.cons hx sx',
        fun _ h => .inl h⟩
    | cons y ys iy =>
      obtain ⟨qy,yq'⟩ := List.forall_mem_cons.mp yq
      obtain ⟨hy,sy'⟩ := List.pairwise_cons.mp sy
      have left (h : q x = false) (le : key x ≤ key y) :
          ∃ zs : List α, zs.filter p = x::xs ∧ zs.filter q = y::ys ∧
            zs.Pairwise (fun a b => key a ≤ key b) ∧
            ∀ a ∈ zs, a ∈ x::xs ∨ a ∈ y::ys := by
        obtain ⟨zs,hp,hq,hs,hm⟩ := ix (y::ys) xp' yq sx' (List.Pairwise.cons hy sy')
          (by simpa [h] using agree)
        refine ⟨x::zs, by simp [px,hp], by simp [h,hq], List.Pairwise.cons ?_ hs, ?_⟩
        · intro a ha
          rcases hm a ha with ha|ha
          · exact hx a ha
          · rcases List.mem_cons.mp ha with rfl|ha
            · exact le
            · exact le.trans (hy a ha)
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact .inl List.mem_cons_self
          · exact (hm a ha).imp_left (List.mem_cons_of_mem _)
      have right (h : p y = false) (le : key y ≤ key x) :
          ∃ zs : List α, zs.filter p = x::xs ∧ zs.filter q = y::ys ∧
            zs.Pairwise (fun a b => key a ≤ key b) ∧
            ∀ a ∈ zs, a ∈ x::xs ∨ a ∈ y::ys := by
        obtain ⟨zs,hp,hq,hs,hm⟩ := iy yq' sy' (by simpa [h] using agree)
        refine ⟨y::zs, by simp [h,hp], by simp [qy,hq], List.Pairwise.cons ?_ hs, ?_⟩
        · intro a ha
          rcases hm a ha with ha|ha
          · rcases List.mem_cons.mp ha with rfl|ha
            · exact le
            · exact le.trans (hx a ha)
          · exact hy a ha
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact .inr List.mem_cons_self
          · exact (hm a ha).imp_right (List.mem_cons_of_mem _)
      cases a : q x <;> cases b : p y
      · exact (le_total (key x) (key y)).elim (left a) (right b)
      · apply left a
        have h : y ∈ (x::xs).filter q := by rw [agree]; simp [b]
        exact hx y (List.mem_filter.mp (show y ∈ xs.filter q by simpa [a] using h)).1
      · apply right b
        have h : x ∈ (y::ys).filter p := by rw [← agree]; simp [a]
        exact hy x (List.mem_filter.mp (show x ∈ ys.filter p by simpa [b] using h)).1
      · simp only [List.filter_cons,a,b,if_true,List.cons.injEq] at agree
        obtain ⟨rfl,eq⟩ := agree
        obtain ⟨zs,hp,hq,hs,hm⟩ := ix ys xp' yq' sx' sy' eq
        refine ⟨x::zs, by simp [px,hp], by simp [a,hq], List.Pairwise.cons ?_ hs, ?_⟩
        · intro i hi
          exact (hm i hi).elim (hx i) (hy i)
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · exact .inl List.mem_cons_self
          · exact (hm i hi).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem nodup_of_projections (p q : α → Bool) (zs : List α)
    (hp : (zs.filter p).Nodup) (hq : (zs.filter q).Nodup)
    (cover : ∀ a ∈ zs, p a = true ∨ q a = true) : zs.Nodup := by
  induction zs with
  | nil => exact .nil
  | cons a zs ih =>
    obtain ⟨h,ht⟩ := List.forall_mem_cons.mp cover
    have tail (r : α → Bool) (hr : ((a::zs).filter r).Nodup) : (zs.filter r).Nodup := by
      cases e : r a <;> simp [e] at hr <;> tauto
    refine List.nodup_cons.mpr ⟨?_,ih (tail p hp) (tail q hq) ht⟩
    intro ha
    rcases h with h|h
    · simp [h,ha] at hp
    · simp [h,ha] at hq

end Bellman.Geometry
