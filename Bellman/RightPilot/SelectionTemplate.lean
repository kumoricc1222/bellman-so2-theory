import Bellman.RightPilot.SelectionDirected

open Set Bellman.SO2

namespace Bellman.RightPilot.Selection

/-- Selection on the actual traversal, using the certified order only to
locate the terminal witness on the visited side of the cut after F. -/
theorem select_template {z l q : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    {ys : List ℂ} (A : S28.Anchors ys) (hn : ys.Nodup)
    (hext : ∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ)
    (pt : Fin 25 → ℂ) (hc : S27.AtomicContacts z l q (cis A.angle) {x | x ∈ ys} pt)
    (hmem : ∀ i, pt i ∈ ys)
    (hF : pt 24 = ys.get A.first) (hM : pt 12 = ys.get A.middle)
    (hT : pt 0 = ys.get A.last)
    (hcuts : ∀ j : ℕ, ∃ mask, (mask ∈ S27.EndpointOrder.masks 10 ∨ mask = 0) ∧
      ∃ flip : Bool, ∀ i ∈ S27.EndpointOrder.alphabet 10,
        (mask.testBit (i : Fin 25).val = true ↔
          if flip then j < ys.idxOf (pt i) else ys.idxOf (pt i) ≤ j)) :
    ∃ σ ∈ Icc (0 : ℝ) (S28.theta z), ∃ c s : Fin ys.length,
      A.first < c ∧ s ≤ A.first ∧
      dot (cis (Real.pi + σ) * cis A.angle) (ys.get c) =
        dot (cis (Real.pi + σ) * cis A.angle) (ys.get s) ∧
      (∀ x ∈ ys, dot (cis (Real.pi + σ) * cis A.angle) x ≤
        dot (cis (Real.pi + σ) * cis A.angle) (ys.get c)) ∧
      dot (Complex.I * (cis (Real.pi + σ) * cis A.angle)) (ys.get c) <
        dot (Complex.I * (cis (Real.pi + σ) * cis A.angle)) (ys.get s) ∧
      (σ = 0 → ys.get c = pt 12) ∧ (σ = S28.theta z → ys.get s = pt 15) := by
  classical
  let i := A.middle
  let d : Fin ys.length := ⟨ys.idxOf (pt 15), List.idxOf_lt_length (hmem 15)⟩
  have hd : ys.get d = pt 15 := List.getElem_idxOf (List.idxOf_lt_length (hmem 15))
  have hvF : ys.idxOf (pt 24) = A.first.val := by
    rw [hF, List.get_eq_getElem, List.idxOf_getElem hn]
  have hvM : ys.idxOf (pt 12) = A.middle.val := by
    rw [hM, List.get_eq_getElem, List.idxOf_getElem hn]
  have h15 : ys.idxOf (pt 15) ≤ A.first.val := by
    apply r_before_cut (fun i => ys.idxOf (pt i)) A.first.val
    · exact hvF.le
    · rw [hvM]; exact A.first_lt_middle
    · exact hcuts A.first.val
  have hdU : ¬ A.first < d := by exact not_lt_of_ge h15
  have hi0 : ∀ j : Fin ys.length, dot (cis (Real.pi + 0) * cis A.angle) (ys.get j) ≤
      dot (cis (Real.pi + 0) * cis A.angle) (ys.get i) := by
    have hneg : cis (Real.pi + 0) * cis A.angle = -cis A.angle := by
      rw [add_zero, cis_pi]; ring
    intro j
    rw [hneg]
    have hh := A.middle_max j
    change dot (-cis A.angle) (ys.get j) ≤ dot (-cis A.angle) (ys.get A.middle) at hh
    exact hh
  have hdθ : ∀ j : Fin ys.length, dot (cis (Real.pi + S28.theta z) * cis A.angle)
      (ys.get j) ≤ dot (cis (Real.pi + S28.theta z) * cis A.angle) (ys.get d) := by
    intro j
    rw [hd]
    exact (template_endpoint_support hz hmem hc).2 _ (List.get_mem _ _)
  obtain ⟨σ, hσ, c, s, hc', hs, heq, hm, ht, h0, hθ⟩ :=
    directed_angular_canonical ys.get (List.nodup_iff_injective_get.mp hn)
      (fun j => hext _ (List.get_mem _ _)) (cis A.angle) (norm_cis _) (S28.theta z)
      (S28.theta_mem hz).1 ((S28.theta_mem hz).2.le.trans (by linarith [Real.pi_pos]))
      (fun j => A.first < j) i A.first_lt_middle hi0 d hdU hdθ
  refine ⟨σ, hσ, c, s, hc', le_of_not_gt hs, heq, ?_, ht, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := List.get_of_mem hx
    rw [← hj]
    exact hm j
  · intro h
    rw [h0 h]
    exact hM.symm
  · intro h
    rw [hθ h]
    exact hd

end Bellman.RightPilot.Selection
