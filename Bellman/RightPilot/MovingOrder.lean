import Bellman.RightPilot.Tied
import Bellman.SO2.S26.AdaptiveEdgeGeometry

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

noncomputable def bearing (θ σ : ℝ) : Fin 15 → ℝ :=
  ![0, θ, Real.pi/2, Real.pi/2+σ, θ+Real.pi/2, Real.pi-θ, Real.pi, Real.pi+σ, Real.pi+σ, θ+Real.pi, 3*Real.pi/2, θ+3*Real.pi/2, 2*Real.pi-θ, 2*Real.pi-θ+σ, 2*Real.pi]

theorem bearing_eq (z σ : ℝ) (n : ℂ) (i : Fin 15) :
    aeDirection z σ n i = cis (bearing (S28.theta z) σ i) * n := by
  fin_cases i <;> rfl

private theorem adjacent {R : Fin 15 → Fin 15 → Prop}
    (tr : ∀ i j k, R i j → R j k → R i k)
    (step : ∀ i : Fin 14, R i.castSucc i.succ) :
    ∀ i j, i < j → R i j := by
  have aux (d : ℕ) (i j : Fin 15) (h : j.val = i.val + d + 1) : R i j := by
    induction d generalizing j with
    | zero =>
      let l : Fin 14 := ⟨i.val, by omega⟩
      have e : l.succ = j := Fin.ext (by simp [l]; omega)
      rw [← e]
      exact step l
    | succ d ih =>
      let l : Fin 14 := ⟨i.val + d + 1, by omega⟩
      have e : l.succ = j := Fin.ext (by simp [l]; omega)
      rw [← e]
      exact tr i l.castSucc l.succ (ih _ rfl) (step l)
  intro i j h
  exact aux (j.val - i.val - 1) i j (by omega)

private def Before (t : Fin 15 → ℝ) (p : Fin 15 → ℂ) (i j : Fin 15) : Prop :=
  t i < t j ∨ (t i = t j ∧ (p i = p j ∨
    dot (Complex.I * cis (t i)) (p i) < dot (Complex.I * cis (t i)) (p j)))

private theorem before_trans (t : Fin 15 → ℝ) (p : Fin 15 → ℂ) (i j k : Fin 15)
    (h : Before t p i j) (g : Before t p j k) : Before t p i k := by
  rcases h with h | ⟨h,u⟩ <;> rcases g with g | ⟨g,v⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  refine Or.inr ⟨h.trans g, ?_⟩
  rw [← h] at v
  rcases u with u | u <;> rcases v with v | v
  · exact Or.inl (u.trans v)
  · exact Or.inr (by rwa [u])
  · exact Or.inr (by rwa [← v])
  · exact Or.inr (u.trans v)

/-- All possible coincidences of adjacent normal angles, including the
rotating label at the terminal cut. -/
theorem moving_order {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (p : Fin 15 → ℂ) {z σ a : ℝ} (ht : S28.theta z ∈ Ioo 0 (Real.pi/4))
    (hs : σ ∈ Icc 0 (S28.theta z)) (mem : ∀ i, p i ∈ xs)
    (sup : ∀ i, SupportsOn {x | x ∈ xs} (aeDirection z σ (cis a) i) (p i))
    (edge : dot (Complex.I * cis a) (p 14) < dot (Complex.I * cis a) (p 0))
    (cross : dot (Complex.I * (cis (Real.pi + σ) * cis a)) (p 7) <
      dot (Complex.I * (cis (Real.pi + σ) * cis a)) (p 8))
    (lo : σ = 0 → p 2 = p 3 ∧ p 6 = p 7 ∧ p 12 = p 13)
    (hi : σ = S28.theta z → p 3 = p 4 ∧ p 8 = p 9 ∧ p 13 = p 14) :
    ∃ order, CyclicEndRemoval (List.finRange 15) order ∧
      order.Pairwise (fun i j => xs.idxOf (p i) ≤ xs.idxOf (p j)) := by
  let θ := S28.theta z
  let t (i : Fin 15) := a + bearing θ σ i
  have dir (i) : aeDirection z σ (cis a) i = cis (t i) := by
    rw [bearing_eq, mul_comm, ← cis_add]
  have hθ : 0 < θ := ht.1
  have hθ' : θ < Real.pi/4 := ht.2
  have hσ : 0 ≤ σ := hs.1
  have hσ' : σ ≤ θ := hs.2
  have hstep : ∀ i : Fin 14, Before t p i.castSucc i.succ := by
    intro i
    fin_cases i
    · change Before t p 0 1
      left; change a + (0) < a + (θ); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 1 2
      left; change a + (θ) < a + (Real.pi/2); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 2 3
      by_cases e : σ = 0
      · refine Or.inr ⟨?_, Or.inl ((lo e).1)⟩
        change a + (Real.pi/2) = a + (Real.pi/2+σ); rw [e]; ring
      · left; change a + (Real.pi/2) < a + (Real.pi/2+σ); linarith only [hθ,hθ',hσ,hσ',hσ.lt_of_ne (Ne.symm e)]
    · change Before t p 3 4
      by_cases e : σ = θ
      · refine Or.inr ⟨?_, Or.inl ((hi e).1)⟩
        change a + (Real.pi/2+σ) = a + (θ+Real.pi/2); rw [e]; ring
      · left; change a + (Real.pi/2+σ) < a + (θ+Real.pi/2); linarith only [hθ,hθ',hσ,hσ',hσ'.lt_of_ne e]
    · change Before t p 4 5
      left; change a + (θ+Real.pi/2) < a + (Real.pi-θ); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 5 6
      left; change a + (Real.pi-θ) < a + (Real.pi); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 6 7
      by_cases e : σ = 0
      · refine Or.inr ⟨?_, Or.inl ((lo e).2.1)⟩
        change a + (Real.pi) = a + (Real.pi+σ); rw [e]; ring
      · left; change a + (Real.pi) < a + (Real.pi+σ); linarith only [hθ,hθ',hσ,hσ',hσ.lt_of_ne (Ne.symm e)]
    · change Before t p 7 8
      refine Or.inr ⟨rfl, Or.inr ?_⟩
      change dot (Complex.I * cis (a + (Real.pi+σ))) (p 7) < dot (Complex.I * cis (a + (Real.pi+σ))) (p 8)
      rwa [cis_add, mul_comm (cis a)]
    · change Before t p 8 9
      by_cases e : σ = θ
      · refine Or.inr ⟨?_, Or.inl ((hi e).2.1)⟩
        change a + (Real.pi+σ) = a + (θ+Real.pi); rw [e]; ring
      · left; change a + (Real.pi+σ) < a + (θ+Real.pi); linarith only [hθ,hθ',hσ,hσ',hσ'.lt_of_ne e]
    · change Before t p 9 10
      left; change a + (θ+Real.pi) < a + (3*Real.pi/2); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 10 11
      left; change a + (3*Real.pi/2) < a + (θ+3*Real.pi/2); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 11 12
      left; change a + (θ+3*Real.pi/2) < a + (2*Real.pi-θ); linarith only [hθ,hθ',hσ,hσ']
    · change Before t p 12 13
      by_cases e : σ = 0
      · refine Or.inr ⟨?_, Or.inl ((lo e).2.2)⟩
        change a + (2*Real.pi-θ) = a + (2*Real.pi-θ+σ); rw [e]; ring
      · left; change a + (2*Real.pi-θ) < a + (2*Real.pi-θ+σ); linarith only [hθ,hθ',hσ,hσ',hσ.lt_of_ne (Ne.symm e)]
    · change Before t p 13 14
      by_cases e : σ = θ
      · refine Or.inr ⟨?_, Or.inl ((hi e).2.2)⟩
        change a + (2*Real.pi-θ+σ) = a + (2*Real.pi); rw [e]; ring
      · left; change a + (2*Real.pi-θ+σ) < a + (2*Real.pi); linarith only [hθ,hθ',hσ,hσ',hσ'.lt_of_ne e]
  have pair := adjacent (before_trans t p) hstep
  have hl : t 0 = a := by change a + 0 = _; rw [add_zero]
  have hr : t 14 = a+2*Real.pi := rfl
  have hl' (i : Fin 15) (h : 0 < i) : a < t i := by
    have one : a < t 1 := by change a < a+θ; linarith
    by_cases e : i = 1
    · rwa [e]
    rcases pair 1 i (by omega) with u | ⟨u,_⟩
    · exact one.trans u
    · exact one.trans_eq u
  have hr' (i : Fin 15) (h : i < 14) : Before t p i 14 := pair i 14 h
  refine tied_traversal hn he hmin p t a mem (fun i => by rw [← dir]; exact sup i)
    ?_ 0 14 hl hr ?_ ?_ edge ?_
  · intro i
    constructor
    · rcases eq_or_ne i 0 with e | e
      · rw [e, hl]
      · exact (hl' i (by omega)).le
    · by_cases e : i = 14
      · rw [e,hr]
      rcases hr' i (by omega) with u | ⟨u,_⟩ <;> rw [← hr] <;> exact u.le
  · intro i e
    by_cases g : i = 0
    · rw [g]
    · exact ((hl' i (by omega)).ne e.symm).elim
  · intro i e
    by_cases g : i = 14
    · rw [g]
    by_cases f : i = 13
    · subst i
      change a + (2*Real.pi-θ+σ) = _ at e
      exact (hi (by change σ = θ; linarith)).2.2
    have lim : t 12 < a+2*Real.pi := by change a + (2*Real.pi-θ) < _; linarith
    by_cases m : i = 12
    · exact (lim.ne (m ▸ e)).elim
    rcases pair i 12 (by omega) with u | ⟨u,_⟩
    · exact ((u.trans lim).ne e).elim
    · exact ((u.trans_lt lim).ne e).elim
  · intro i j h ne
    rcases pair i j h with u | ⟨u,v⟩
    · exact Or.inl u
    · exact Or.inr ⟨u,v.resolve_left ne⟩

end Bellman.RightPilot
