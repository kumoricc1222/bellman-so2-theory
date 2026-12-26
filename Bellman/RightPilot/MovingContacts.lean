import Bellman.RightPilot.SelectionTemplate
import Bellman.SO2.S27.AtomicDirections
import Bellman.SO2.S26.AdaptiveEdgeGeometry

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

private theorem max_point (ys : List ℂ) (hne : ys ≠ []) (u : ℂ) :
    ∃ x ∈ ys, SupportsOn {x | x ∈ ys} u x := by
  classical
  have h : ys.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ys hne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨x, hx, hm⟩ := ys.toFinset.exists_max_image (dot u) h
  exact ⟨x, List.mem_toFinset.mp hx, fun y hy => hm y (List.mem_toFinset.mpr hy)⟩

private theorem support_eq {ys : List ℂ} {u x : ℂ} (hx : x ∈ ys)
    (hm : SupportsOn {x | x ∈ ys} u x) : dot u x = support {x | x ∈ ys} u :=
  (dot_le_support (List.finite_toSet ys).isCompact hx u).antisymm
    (support_le ⟨x, hx⟩ hm)

private theorem fixed_support {z l q : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    {ys : List ℂ} {n : ℂ} {pt : Fin 25 → ℂ}
    (hc : S27.AtomicContacts z l q n {x | x ∈ ys} pt) (f : Fin 10) (j : Fin 3) :
    dot (cis (S27.labelAngle (S28.theta z) (S27.entryAngle z l) q (S27.labelOf f j)) * n)
        (pt (S27.labelOf f j)) =
      support {x | x ∈ ys}
        (cis (S27.labelAngle (S28.theta z) (S27.entryAngle z l) q (S27.labelOf f j)) * n) := by
  rw [← S27.direction_agrees_with_label hz l q n f j]
  exact hc.1 f j

/-- Realize the moving fifteen-mark calibration. At a coincident angle
use the same support point on both labels. -/
theorem moving_contacts {z l q σ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    {ys : List ℂ} {a : ℝ} {pt : Fin 25 → ℂ}
    (hc : S27.AtomicContacts z l q (cis a) {x | x ∈ ys} pt)
    (hmem : ∀ i, pt i ∈ ys) {C S : ℂ} (hC : C ∈ ys) (hS : S ∈ ys)
    (hCm : SupportsOn {x | x ∈ ys} (cis (Real.pi + σ) * cis a) C)
    (hCS : dot (cis (Real.pi + σ) * cis a) C = dot (cis (Real.pi + σ) * cis a) S)
    (hC0 : σ = 0 → C = pt 12) (hSθ : σ = S28.theta z → S = pt 15) :
    ∃ p : Fin 15 → ℂ, aeContacts z σ (cis a) {x | x ∈ ys} p ∧
      (∀ i, p i ∈ ys) ∧ (∀ i q, aeTo25 i = some q → p i = pt q) ∧
      p 7 = C ∧ p 8 = S ∧
      (σ = 0 → p 2 = p 3 ∧ p 6 = p 7 ∧ p 12 = p 13) ∧
      (σ = S28.theta z → p 3 = p 4 ∧ p 8 = p 9 ∧ p 13 = p 14) := by
  classical
  have hne : ys ≠ [] := fun h => by simpa [h] using hmem 0
  let u := cis (Real.pi / 2 + σ) * cis a
  let w := cis (2 * Real.pi - S28.theta z + σ) * cis a
  let v := if σ = 0 then pt 5 else if σ = S28.theta z then pt 8
    else (max_point ys hne u).choose
  let h := if σ = 0 then pt 21 else if σ = S28.theta z then pt 24
    else (max_point ys hne w).choose
  let p : Fin 15 → ℂ := ![pt 0, pt 3, pt 5, v, pt 8, pt 9, pt 12, C, S,
    pt 15, pt 17, pt 20, pt 21, h, pt 24]
  have H (f : Fin 10) (j : Fin 3) := fixed_support hz hc f j
  have e0 : dot (cis 0 * cis a) (pt 0) = support {x | x ∈ ys} (cis 0 * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 0 0
  have e1 : dot (cis (S28.theta z) * cis a) (pt 3) =
      support {x | x ∈ ys} (cis (S28.theta z) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 1 2
  have e2 : dot (cis (Real.pi / 2) * cis a) (pt 5) =
      support {x | x ∈ ys} (cis (Real.pi / 2) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 2 1
  have e4 : dot (cis (S28.theta z + Real.pi / 2) * cis a) (pt 8) =
      support {x | x ∈ ys} (cis (S28.theta z + Real.pi / 2) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 0 1
  have e5 : dot (cis (Real.pi - S28.theta z) * cis a) (pt 9) =
      support {x | x ∈ ys} (cis (Real.pi - S28.theta z) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 3 0
  have e6 : dot (cis Real.pi * cis a) (pt 12) =
      support {x | x ∈ ys} (cis Real.pi * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 1 0
  have e9 : dot (cis (S28.theta z + Real.pi) * cis a) (pt 15) =
      support {x | x ∈ ys} (cis (S28.theta z + Real.pi) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 0 2
  have e10 : dot (cis (3 * Real.pi / 2) * cis a) (pt 17) =
      support {x | x ∈ ys} (cis (3 * Real.pi / 2) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 3 1
  have e11 : dot (cis (S28.theta z + 3 * Real.pi / 2) * cis a) (pt 20) =
      support {x | x ∈ ys} (cis (S28.theta z + 3 * Real.pi / 2) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 1 1
  have e12 : dot (cis (2 * Real.pi - S28.theta z) * cis a) (pt 21) =
      support {x | x ∈ ys} (cis (2 * Real.pi - S28.theta z) * cis a) := by
    simpa [S27.labelAngle, S27.labelOf] using H 2 0
  have e14 : dot (cis (2 * Real.pi) * cis a) (pt 24) =
      support {x | x ∈ ys} (cis (2 * Real.pi) * cis a) := by
    have hp : cis (2 * Real.pi) = 1 := by
      simpa using cis_periodic 0
    have e0' : dot (cis a) (pt 0) = support {x | x ∈ ys} (cis a) := by
      simpa using e0
    rw [hp, one_mul, hc.2, e0']

  have hθ : S28.theta z ≠ 0 := (S28.theta_mem hz).1.ne'
  have ev : dot u v = support {x | x ∈ ys} u := by
    by_cases h0 : σ = 0
    · simp only [v, if_pos h0, u, h0, add_zero]
      exact e2
    by_cases h1 : σ = S28.theta z
    · simp only [v, if_neg h0, if_pos h1]
      have hu : u = cis (S28.theta z + Real.pi / 2) * cis a := by
        dsimp [u]; rw [h1, add_comm]
      rw [hu]
      exact e4
    · simp only [v, if_neg h0, if_neg h1]
      exact support_eq (max_point ys hne u).choose_spec.1
        (max_point ys hne u).choose_spec.2
  have eh : dot w h = support {x | x ∈ ys} w := by
    by_cases h0 : σ = 0
    · simp only [h, if_pos h0, w, h0, add_zero]
      exact e12
    by_cases h1 : σ = S28.theta z
    · simp only [h, if_neg h0, if_pos h1]
      have hw : w = cis (2 * Real.pi) * cis a := by
        dsimp [w]; rw [h1]; congr 2; ring
      rw [hw]
      exact e14
    · simp only [h, if_neg h0, if_neg h1]
      exact support_eq (max_point ys hne w).choose_spec.1
        (max_point ys hne w).choose_spec.2
  have hv : v ∈ ys := by
    dsimp [v]
    split
    · exact hmem 5
    split
    · exact hmem 8
    · exact (max_point ys hne u).choose_spec.1
  have hh : h ∈ ys := by
    dsimp [h]
    split
    · exact hmem 21
    split
    · exact hmem 24
    · exact (max_point ys hne w).choose_spec.1
  have ec : dot (cis (Real.pi + σ) * cis a) C =
      support {x | x ∈ ys} (cis (Real.pi + σ) * cis a) :=
    support_eq hC hCm
  have es : dot (cis (Real.pi + σ) * cis a) S =
      support {x | x ∈ ys} (cis (Real.pi + σ) * cis a) := hCS.symm.trans ec
  refine ⟨p, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i
      · simpa [p, aeDirection] using e0
      · simpa [p, aeDirection] using e1
      · simpa [p, aeDirection] using e2
      · exact ev
      · simpa [p, aeDirection] using e4
      · simpa [p, aeDirection] using e5
      · simpa [p, aeDirection] using e6
      · exact ec
      · exact es
      · simpa [p, aeDirection] using e9
      · simpa [p, aeDirection] using e10
      · simpa [p, aeDirection] using e11
      · simpa [p, aeDirection] using e12
      · exact eh
      · simpa [p, aeDirection] using e14
    · exact ⟨by simpa [p] using hc.2, by simpa [p] using hCS⟩
  · intro i
    fin_cases i <;> simp [p] <;> first | apply hmem | assumption
  · intro i q
    fin_cases i <;> simp [aeTo25, p] <;> aesop
  · intro e
    simp [p, v, h, e, hC0 e]
  · intro e
    simp [p, v, h, e, hθ, hSθ e]

end Bellman.RightPilot
