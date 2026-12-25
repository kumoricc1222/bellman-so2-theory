import Bellman.SO2.MarkedBoundary

/-! A pair of marks sharing the cut direction is assigned the two extreme
ends of its support line. Other weak contacts may be tied as well. -/

namespace Bellman.SO2

open Set

private theorem finite_angle_gap {α : Type*} (l : List α) (ang : α → ℝ) :
    ∃ ρ > 0, ∀ i ∈ l, ∀ j ∈ l, ang i < ang j → 2*ρ < ang j-ang i := by
  classical
  let pool := (l.toFinset.product l.toFinset).image (fun p => ang p.2-ang p.1)
  let gaps := insert (1 : ℝ) (pool.filter (0 < ·))
  have hne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := gaps.min' hne
  have hd : 0 < d := by
    have hg := Finset.min'_mem gaps hne
    change d ∈ insert (1 : ℝ) (pool.filter (0 < ·)) at hg
    rcases Finset.mem_insert.mp hg with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  refine ⟨d/4, by positivity, fun i hi j hj hij => ?_⟩
  have hm : ang j-ang i ∈ gaps := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨by simpa,by simpa⟩,rfl⟩,sub_pos.mpr hij⟩)
  have hb := Finset.min'_le gaps _ hm
  change d ≤ ang j-ang i at hb
  linarith only [hd,hb]

/-- A shortest extreme traversal induces a chronological order on the marks
with ties allowed within a single vertex visit. The input normal cycle
starts at the upper tangential endpoint and ends at the lower one. -/
theorem cyclic_weak_marked_traversal {α : Type*} {xs : List ℂ} {inner : List α} {first last : α}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (point : α → ℂ) (ang : α → ℝ) {cut : ℝ}
    (hfirst : ang first = cut) (hlast : ang last = cut+2*Real.pi)
    (hmarks : ∀ i ∈ first::(inner++[last]), point i ∈ xs ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
    (hangle : (first::(inner++[last])).Pairwise (fun i j => ang i < ang j))
    (hedge : dot (Complex.I*cis cut) (point last) < dot (Complex.I*cis cut) (point first)) :
    let marks := first::(inner++[last])
    ∃ order : List α, CyclicEndRemoval marks order ∧
      ∃ bs : List (List α), order = bs.flatten ∧
        List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
          bs (xs.filter (fun x => decide (∃ i ∈ marks, point i = x))) := by
  classical
  let marks := first::(inner++[last])
  let S : Set ℂ := {x | x ∈ xs}
  have hf : first ∈ marks := by simp [marks]
  have hl : last ∈ marks := by simp [marks]
  have hpf : point first ∈ S := (hmarks first hf).1
  have hpl : point last ∈ S := (hmarks last hl).1
  have hsf : SupportsOn S (cis cut) (point first) := by
    simpa only [hfirst] using (hmarks first hf).2
  have hsl : SupportsOn S (cis cut) (point last) := by
    simpa only [hlast,cis_periodic cut] using (hmarks last hl).2
  have hface : dot (cis cut) (point first) = dot (cis cut) (point last) :=
    (hsl _ hpf).antisymm (hsf _ hpl)
  have hpne : point last ≠ point first := fun h => hedge.ne (congrArg (dot (Complex.I*cis cut)) h)
  have hcut : ∀ x ∈ xs, ¬ StrictSupportOn S (cis cut) x :=
    fun x hx => no_strict_support_at_edge_cut hpl hpf hpne hface hsl hx
  obtain ⟨ρ,hρ,hgap⟩ := finite_angle_gap marks ang
  obtain ⟨δ,hδ,hexpose⟩ := expose_support_edge_ends (List.finite_toSet xs) he
    hpl hpf hsl hsf hedge
  let ε := (min δ ρ)/2
  have hε : 0 < ε := half_pos (lt_min hδ hρ)
  have hεδ : ε < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hερ : ε < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  have hwidth := hgap first hf last hl (by rw [hfirst,hlast]; linarith only [Real.pi_pos])
  have hchoose (i : α) (hi : i ∈ marks) :
      ∃ t ∈ Ioo cut (cut+2*Real.pi), |t-ang i| < ρ ∧ StrictSupportOn S (cis t) (point i) := by
    by_cases hif : i = first
    · subst i
      refine ⟨cut+ε,⟨by linarith only [hε],by linarith only [hερ,hρ,hwidth,hfirst,hlast]⟩,
        ?_,(hexpose ε ⟨hε,hεδ⟩).2⟩
      rw [hfirst,add_sub_cancel_left,abs_of_pos hε]
      exact hερ
    by_cases hil : i = last
    · subst i
      refine ⟨cut+2*Real.pi-ε,⟨by linarith only [hερ,hρ,hwidth,hfirst,hlast],
        by linarith only [hε]⟩,?_,?_⟩
      · rw [hlast,show cut+2*Real.pi-ε-(cut+2*Real.pi) = -ε by ring, abs_neg,abs_of_pos hε]
        exact hερ
      · rw [show cut+2*Real.pi-ε = (cut-ε)+2*Real.pi by ring, cis_periodic]
        exact (hexpose ε ⟨hε,hεδ⟩).1
    have hin : i ∈ inner := by simpa [marks,hif,hil] using hi
    have hfi := List.rel_of_pairwise_cons hangle (List.mem_append_left _ hin)
    have hil' := List.Pairwise.rel_of_mem_append hangle.of_cons hin (List.mem_singleton_self last)
    obtain ⟨t,ht,hs⟩ := exists_strict_support_near (List.finite_toSet xs) he hρ
      (hmarks i hi).1 (hmarks i hi).2
    have ht' := abs_lt.mp ht
    refine ⟨t,⟨?_,?_⟩,ht,hs⟩
    · linarith only [hgap first hf i hi hfi,hfirst,ht'.1,hρ]
    · linarith only [hgap i hi last hl hil',hlast,ht'.2,hρ]
  let T (i : α) : ℝ := if hi : i ∈ marks then Classical.choose (hchoose i hi) else 0
  have ht (i : α) (hi : i ∈ marks) :
      T i ∈ Ioo cut (cut+2*Real.pi) ∧ |T i-ang i| < ρ ∧
        StrictSupportOn S (cis (T i)) (point i) := by
    simpa only [T,dif_pos hi] using Classical.choose_spec (hchoose i hi)
  have hs : marks.Pairwise (fun i j => T i < T j) := by
    apply List.Pairwise.imp_of_mem _ hangle
    intro i j hi hj hij
    linarith only [hgap i hi j hj hij,(abs_lt.mp (ht i hi).2.1).2,(abs_lt.mp (ht j hj).2.1).1]
  exact cyclic_marked_traversal hn he hmin hcut point T
    (fun i hi => ⟨(hmarks i hi).1,(ht i hi).1,(ht i hi).2.2⟩) hs (by simp [marks])

end Bellman.SO2
