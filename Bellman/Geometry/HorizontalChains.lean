import Bellman.Triangle.ClosedMarks

open Set List Bellman.SO2 Bellman.General
namespace Bellman.Geometry

private theorem pair_order {α : Type*} {xs : List α} {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    [x,y] <+ xs ∨ [y,x] <+ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hxt
    · exact .inl ((singleton_sublist.mpr (mem_of_ne_of_mem (Ne.symm ne) hy)).cons₂ x)
    rcases List.mem_cons.mp hy with rfl|hyt
    · exact .inr ((singleton_sublist.mpr hxt).cons₂ y)
    exact (ih hxt hyt).imp (fun h => h.cons _) (fun h => h.cons _)

/-- With F on the right, a counterclockwise list starting there must
continue immediately to T. This also identifies the seam orientation. -/
theorem top_successor {f t : ℂ} {xs : List ℂ}
    (ho : OrientedBoundary (f::xs)) (ht : t ∈ f::xs) (right : t.re < f.re)
    (hf : SupportsOn {x | x ∈ f::xs} Complex.I f)
    (htop : SupportsOn {x | x ∈ f::xs} Complex.I t) : ∃ ys, xs = t::ys := by
  have ne : t ≠ f := fun e => by rw [e] at right; exact (lt_irrefl _ right)
  have h := mem_of_ne_of_mem ne ht
  obtain ⟨l,r,rfl⟩ := append_of_mem h
  cases l with
  | nil => exact ⟨r,rfl⟩
  | cons p ps =>
    have st : 0 < sideOfChord f p t :=
      ho (((singleton_sublist.mpr (show t ∈ ps ++ t::r by simp)).cons₂ p).cons₂ f)
    have eq : t.im = f.im := by
      have h1 := hf t ht
      have h2 := htop f (by simp)
      simp [dot] at h1 h2
      exact le_antisymm h1 h2
    have le : p.im ≤ f.im := by simpa [dot] using hf p (by simp)
    have bad := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr right.le)
    simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im,eq] at st
    exfalso; linarith

/-- Right and left chains, including both endpoints. The chosen bottom
vertex is arbitrary. No strictness of its supporting line is used. -/
theorem horizontal_chains {f t m p u : ℂ} {xs visit : List ℂ}
    (ho : OrientedBoundary (f::xs)) (nd : (f::xs).Nodup)
    (cy : CyclicEndRemoval (f::xs) visit)
    (ht : t ∈ f::xs) (hm : m ∈ f::xs) (hp : p ∈ f::xs)
    (right : t.re < f.re)
    (hf : SupportsOn {x | x ∈ f::xs} Complex.I f)
    (htop : SupportsOn {x | x ∈ f::xs} Complex.I t)
    (hbot : SupportsOn {x | x ∈ f::xs} (-Complex.I) m)
    (hpoint : SupportsOn {x | x ∈ f::xs} u p)
    (time : ℂ → ℕ) (hs : visit.Pairwise (fun a b => time a ≤ time b))
    (fm : time f < time m) (mt : time m < time t) :
    (0 < u.re → (p = f ∨ p = m ∨ [f,t,m,p] <+ f::xs) ∧ time p ≤ time m) ∧
    (u.re < 0 → (p = t ∨ p = m ∨ [f,t,p,m] <+ f::xs) ∧ time m ≤ time p) := by
  classical
  obtain ⟨ys,rfl⟩ := top_successor ho ht right hf htop
  have hmf : m ≠ f := fun e => by rw [e] at fm; omega
  have hmt : m ≠ t := fun e => by rw [e] at mt; omega
  have hm' := mem_of_ne_of_mem hmt (mem_of_ne_of_mem hmf hm)
  have eq : t.im = f.im := by
    have h1 := hf t ht
    have h2 := htop f (by simp)
    simp [dot] at h1 h2
    exact le_antisymm h1 h2
  have supf := hpoint f (by simp)
  have supt := hpoint t ht
  have order (pf : p ≠ f) (pt : p ≠ t) (pm : p ≠ m) :
      [f,t,m,p] <+ f::t::ys ∨ [f,t,p,m] <+ f::t::ys := by
    have hp' := mem_of_ne_of_mem pt (mem_of_ne_of_mem pf hp)
    exact (pair_order hm' hp' (Ne.symm pm)).imp
      (fun h => (h.cons₂ t).cons₂ f) (fun h => (h.cons₂ t).cons₂ f)
  constructor
  · intro hu
    by_cases pf : p = f
    · exact ⟨.inl pf,pf.symm ▸ fm.le⟩
    by_cases pm : p = m
    · exact ⟨.inr (.inl pm),by rw [pm]⟩
    have pt : p ≠ t := by
      intro e; rw [e] at supf
      simp only [dot,eq] at supf
      linarith [mul_lt_mul_of_pos_left right hu]
    have sub : [f,t,m,p] <+ f::t::ys := by
      rcases order pf pt pm with h|h
      · exact h
      have st : 0 < sideOfChord f p m := ho
        ((((Sublist.refl [p,m]).cons t).cons₂ f).trans h)
      have opposite := support_triple_side_nonneg
        (hbot p hp) (hbot f (by simp)) (hpoint m hm) supf (hf m hm) (hf p hp)
        (.inl ⟨by simpa [cross] using hu,by simpa [cross] using hu⟩)
      have e : sideOfChord m p f = -sideOfChord f p m := by
        simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
      linarith
    refine ⟨.inr (.inr sub),?_⟩
    by_contra! bad
    exact (not_le_of_gt mt) ((witness_arc cy nd f t m p sub time hs (time m)).1 fm.le le_rfl bad)
  · intro hu
    by_cases pt : p = t
    · exact ⟨.inl pt,pt.symm ▸ mt.le⟩
    by_cases pm : p = m
    · exact ⟨.inr (.inl pm),by rw [pm]⟩
    have pf : p ≠ f := by
      intro e; rw [e] at supt
      simp only [dot,eq] at supt
      linarith [mul_lt_mul_of_neg_left right hu]
    have sub : [f,t,p,m] <+ f::t::ys := by
      rcases order pf pt pm with h|h
      · have st : 0 < sideOfChord f m p := ho
          ((((Sublist.refl [m,p]).cons t).cons₂ f).trans h)
        have opposite := support_triple_side_nonneg
          (hf p hp) (hf m hm) supf (hpoint m hm) (hbot f (by simp)) (hbot p hp)
          (.inl ⟨by simpa [cross] using hu,by simpa [cross] using hu⟩)
        have e : sideOfChord f p m = -sideOfChord f m p := by
          simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
        linarith
      exact h
    refine ⟨.inr (.inr sub),?_⟩
    by_contra! bad
    have got := (witness_arc cy nd f t p m sub time hs (max (time f) (time p))).1
      (le_max_left _ _) (le_max_right _ _) (max_lt fm bad)
    exact (not_le_of_gt ((max_lt fm bad).trans mt)) got

end Bellman.Geometry
