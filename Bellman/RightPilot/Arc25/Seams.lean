import Bellman.RightPilot.Arc25.Joining

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Cell

def Matches (a b : Cell) : Prop :=
  ∀ {z : ℝ} {x y : Vec},
    a.Contains z (x 0) (x 1) (x 2) → Root z (x 0) (x 1) (x 2) →
    b.Contains z (y 0) (y 1) (y 2) → Root z (y 0) (y 1) (y 2) → x = y

def Ordered (a b : Cell) : Prop :=
  a.Z.rational.lo < a.Z.rational.hi ∧ a.Z.rational.hi ≤ b.Z.rational.lo ∧ a.Matches b

theorem ordered_of_check {a b : Cell} {Q : Preconditioner}
    (hc : a.joinCheck b Q = some true)
    (ha : a.admissible) (hb : b.admissible)
    (hl : a.Z.rational.lo < a.Z.rational.hi ∧ a.Z.rational.hi ≤ b.Z.rational.lo) :
    Ordered a b := by
  refine ⟨hl.1,hl.2,?_⟩
  intro z x y hx rx hy ry
  have dx := (domain_coords (x := x) hx.1).mpr hx
  have dy := (domain_coords (x := y) hy.1).mpr hy
  obtain ⟨hz,r⟩ := ha.range hx.1 dx
  obtain ⟨_,s⟩ := hb.range hy.1 dy
  exact joinCheck_sound hc hx.1 hy.1 dx dy ((scalar_iff hz r).mpr rx) ((scalar_iff hz s).mpr ry)

theorem ordered_trans {a b c : Cell} (h : a.Ordered b) (k : b.Ordered c) : a.Ordered c := by
  have hlt := (h.2.1.trans_lt k.1).trans_le k.2.1
  refine ⟨h.1,hlt.le,?_⟩
  intro z x y hx _ hy _
  exact False.elim ((not_lt_of_ge (hy.1.1.trans hx.1.2)) (Rat.cast_lt.mpr hlt))

theorem prepend {a b : Cell} {l : List Cell} (h : a.Ordered b)
    (hs : (b::l).Pairwise Ordered) : (a::b::l).Pairwise Ordered := by
  refine List.pairwise_cons.mpr ⟨?_,hs⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h
  · exact ordered_trans h ((List.pairwise_cons.mp hs).1 _ hc)

theorem matches_all {l : List Cell} (hs : l.Pairwise Ordered)
    (hu : ∀ c ∈ l, UniqueRoot c) : ∀ c ∈ l, ∀ d ∈ l, Matches c d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    intro c hc' d hd'
    rcases List.mem_cons.mp hc' with rfl | hc <;> rcases List.mem_cons.mp hd' with rfl | hd
    · intro z x y hx rx hy ry
      exact (hu _ List.mem_cons_self z hx.1).unique ⟨hx,rx⟩ ⟨hy,ry⟩
    · exact (h _ hd).2.2
    · intro z x y hx rx hy ry
      exact ((h _ hc).2.2 hy ry hx rx).symm
    · exact ih hs (fun b hb => hu b (List.mem_cons_of_mem _ hb)) c hc d hd

end Bellman.RightPilot.Arc25.Cell
