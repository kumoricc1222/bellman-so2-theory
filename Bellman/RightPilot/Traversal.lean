import Bellman.RightPilot.Projection
import Bellman.RightPilot.BandCover

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

theorem theta_cap {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    S28.theta z ≤ 513/1000 := by
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [zEvent_mem_slab.2]⟩
  have hr : 4906/10000 ≤ (sinInterval (513/1000)).rational.lo := by decide +kernel
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  have hh := hr'.trans (sinInterval_sound (x := 513/1000) (by rw [abs_le]; norm_num)).1
  push_cast at hh
  apply le_of_not_gt
  intro h
  have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [Real.pi_pos] : -(Real.pi/2) ≤ (513:ℝ)/1000)
    (show S28.theta z ≤ Real.pi/2 from Real.arcsin_le_pi_div_two _) h.le
  rw [S28.theta_sin hz] at hle
  have hu := zEvent_spec.1.2
  norm_num [zEventHi] at hu
  have sq := pow_le_pow_left₀ (by norm_num) (hh.trans hle) 2
  rw [legB_sq hz.1.le] at sq
  linarith only [sq, b, hu]

/-- The geometry of the moving edge is separate from all weight estimates.
The old points must be preserved on the eleven common labels. -/
def MovingEdge (z : ℝ) : Prop :=
  ∀ (ys : List ℂ) (A : S28.Anchors ys), ys.Nodup →
    (∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ) →
    (∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws) →
    Template z ys A →
    ∃ (σ : ℝ) (p : Fin 15 → ℂ) (order : List (Fin 15)),
      σ ∈ Icc 0 (S28.theta z) ∧ (∀ i, p i ∈ ys) ∧
      aeContacts z σ (cis A.angle) {x | x ∈ ys} p ∧
      CyclicEndRemoval (List.finRange 15) order ∧
      order.Pairwise (fun i l => ys.idxOf (p i) ≤ ys.idxOf (p l)) ∧
      ys.idxOf (p 14) < ys.idxOf (p 7) ∧ ys.idxOf (p 8) ≤ ys.idxOf (p 14) ∧
      ∃ u : Fin 25 → ℕ, (∀ i q, aeTo25 i = some q → ys.idxOf (p i) = u q) ∧
        ∀ j : ℕ, ∃ mask, (mask ∈ S27.EndpointOrder.masks 10 ∨ mask = 0) ∧ ∃ f : Bool,
          ∀ i ∈ S27.EndpointOrder.alphabet 10,
            (mask.testBit i.val = true ↔ if f then j < u i else u i ≤ j)

theorem template_lower_of_edge {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (edge : MovingEdge z)
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidWeights z σ w) :
    TemplateLower z := by
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [zEvent_mem_slab.2]⟩
  intro ys A hn he hmin m hm hsy templ
  obtain ⟨σ, p, order, hs, hmem, hc, ho, ht, fc, sf, u, same, cert⟩ :=
    edge ys A hn he hmin templ
  obtain ⟨w, hw⟩ := weights σ hs
  let x (i : ℕ) := ys.getD i 0
  let v (i : Fin 15) := ys.idxOf (p i)
  let k := ys.length - 1
  have hv' (i : Fin 15) : v i < ys.length := List.idxOf_lt_length (hmem i)
  have hv (i : Fin 15) : v i ≤ k := by have h := hv' i; omega
  have heq (i : Fin 15) : x (v i) = p i := by
    simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv' i), Option.getD_some]
    exact List.getElem_idxOf (hv' i)
  have hys : ys = (List.range (k + 1)).map x := by
    apply List.ext_getElem
    · simp [k]; have := A.first.isLt; omega
    · intro i hi hj
      simp only [x, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
  have hxc : aeContacts z σ (cis A.angle) {x | x ∈ ys} (fun i => x (v i)) := by
    simpa only [heq] using hc
  conv_rhs => rw [hys, chainLength_range_map]
  exact (mul_le_mul_of_nonneg_right hw.mass hm).trans
    (ae_finite_mass_le_traversal hz σ x v k m hxc w (hw.nonneg 0) (hw.nonneg 1) (hw.nonneg 2)
      (hw.nonneg 3) hw.first (hw.nonneg 4) hw.second hv
      (fun α => hsy _ (by rw [norm_mul, norm_cis, norm_cis, mul_one]))
      (fun j _ => physical_bound hz (norm_cis A.angle) hw ho ht fc sf same j (cert j)))

theorem solve_of_edge_weights {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (edge : MovingEdge z)
    (small_angle : ∀ σ ∈ Icc (0:ℝ) (1/100), ∃ w, ValidWeights z σ w)
    (large_angle : ∀ σ ∈ Icc (1/100:ℝ) (513/1000), ∃ w, ValidWeights z σ w) :
    Solves z (zPath z) (totalLength z) := by
  apply solve_of_template a b
  apply template_lower_of_edge a b edge
  intro σ h
  rcases le_total σ (1/100) with h' | h'
  · exact small_angle σ ⟨h.1, h'⟩
  · exact large_angle σ ⟨h', h.2.trans (theta_cap a b)⟩

end Bellman.RightPilot
