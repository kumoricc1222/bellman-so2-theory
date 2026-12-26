import Bellman.SO2.WeakMarkedBoundary
import Bellman.SO2.MarkedChronology

open Set Bellman.SO2
namespace Bellman.RightPilot

/-- Normal angles may repeat. Distinct contacts with the same internal
normal are sorted by increasing tangent coordinate. Marks at the two ends
of the angular interval must agree with the designated cut endpoints. -/
theorem tied_traversal {n : ℕ} {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (p : Fin n → ℂ) (t : Fin n → ℝ) (cut : ℝ)
    (mem : ∀ i, p i ∈ xs)
    (hs : ∀ i, SupportsOn {x | x ∈ xs} (cis (t i)) (p i))
    (range : ∀ i, t i ∈ Icc cut (cut+2*Real.pi))
    (left right : Fin n) (l : t left = cut) (r : t right = cut+2*Real.pi)
    (atL : ∀ i, t i = cut → p i = p left)
    (atR : ∀ i, t i = cut+2*Real.pi → p i = p right)
    (edge : dot (Complex.I * cis cut) (p right) < dot (Complex.I * cis cut) (p left))
    (sorted : ∀ i j, i < j → p i ≠ p j →
      t i < t j ∨ (t i = t j ∧
        dot (Complex.I * cis (t i)) (p i) < dot (Complex.I * cis (t i)) (p j))) :
    ∃ order, CyclicEndRemoval (List.finRange n) order ∧
      order.Pairwise (fun i j => xs.idxOf (p i) ≤ xs.idxOf (p j)) := by
  classical
  let S : Set ℂ := {x | x ∈ xs}
  let marks := List.finRange n
  have hsl : SupportsOn S (cis cut) (p left) := by simpa only [l] using hs left
  have hsr : SupportsOn S (cis cut) (p right) := by simpa only [r, cis_periodic cut] using hs right
  have hf : dot (cis cut) (p left) = dot (cis cut) (p right) :=
    (hsr _ (mem left)).antisymm (hsl _ (mem right))
  have ne : p right ≠ p left := fun e => edge.ne (congrArg _ e)
  have hcut : ∀ x ∈ xs, ¬ StrictSupportOn S (cis cut) x :=
    fun _ hx => no_strict_support_at_edge_cut (mem right) (mem left) ne hf hsr hx
  obtain ⟨δ, hδ, expose⟩ := expose_support_edge_ends (List.finite_toSet xs) he
    (mem right) (mem left) hsr hsl edge
  have near (i : Fin n) (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ a ∈ Ioo cut (cut+2*Real.pi), |a-t i| < ρ ∧ StrictSupportOn S (cis a) (p i) := by
    obtain ⟨ε,hε,hb⟩ := exists_between (lt_min hδ (lt_min hρ Real.pi_pos))
    obtain ⟨hd,hg,hπ⟩ := (show ε < δ ∧ ε < ρ ∧ ε < Real.pi by simpa only [lt_min_iff] using hb)
    by_cases hl : t i = cut
    · rw [atL i hl, hl]
      exact ⟨cut+ε, ⟨by linarith, by linarith⟩, by rw [add_sub_cancel_left,abs_of_pos hε]; exact hg,
        (expose ε ⟨hε,hd⟩).2⟩
    by_cases hr : t i = cut+2*Real.pi
    · rw [atR i hr, hr]
      refine ⟨cut+2*Real.pi-ε, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [show cut+2*Real.pi-ε = (cut-ε)+2*Real.pi by ring, cis_periodic]
        exact (expose ε ⟨hε,hd⟩).1
    have pos := lt_min hρ (lt_min (sub_pos.mpr ((range i).1.lt_of_ne (Ne.symm hl)))
      (sub_pos.mpr ((range i).2.lt_of_ne hr)))
    obtain ⟨a,ha,hx⟩ := exists_strict_support_near (List.finite_toSet xs) he pos (mem i) (hs i)
    rw [lt_min_iff,lt_min_iff] at ha
    exact ⟨a, ⟨by linarith only [(abs_lt.mp ha.2.1).1],
      by linarith only [(abs_lt.mp ha.2.2).2]⟩, ha.1, hx⟩
  obtain ⟨boundary,angle,hp,hccw,hangle,ha⟩ := sort_vertices_at_cut hn he hcut
  have ranked (i j : Fin n) (hij : i < j) (hne : p i ≠ p j) : angle (p i) < angle (p j) := by
    have lift (a b : ℝ) (ha' : a ∈ Ioo cut (cut+2*Real.pi))
        (hb' : b ∈ Ioo cut (cut+2*Real.pi))
        (x : StrictSupportOn S (cis a) (p i)) (y : StrictSupportOn S (cis b) (p j))
        (h : a < b) := strict_support_angle_order (mem i) (mem j) hne
      (hcut _ (mem i)) (hcut _ (mem j)) ha' (ha _ (mem i)).1 hb' (ha _ (mem j)).1
      x (ha _ (mem i)).2 y (ha _ (mem j)).2 h
    rcases sorted i j hij hne with h | ⟨h,ht⟩
    · have hρ : 0 < (t j - t i)/3 := by linarith
      obtain ⟨a,h₁,h₂,h₃⟩ := near i _ hρ
      obtain ⟨b,h₄,h₅,h₆⟩ := near j _ hρ
      exact lift a b h₁ h₄ h₃ h₆ (by linarith only [h,(abs_lt.mp h₂).2,(abs_lt.mp h₅).1])
    have hl : cut < t i := (range i).1.lt_of_ne (fun e => hne
      ((atL i e.symm).trans (atL j (h.symm.trans e.symm)).symm))
    have hr : t i < cut+2*Real.pi := (range i).2.lt_of_ne (fun e => hne
      ((atR i e).trans (atR j (h.symm.trans e)).symm))
    obtain ⟨d,hd,ex⟩ := expose_support_edge_ends (List.finite_toSet xs) he
      (mem i) (mem j) (hs i) (by rw [h]; exact hs j) ht
    obtain ⟨e,h₁,h₂⟩ := exists_between (lt_min hd (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)))
    rw [lt_min_iff,lt_min_iff] at h₂
    obtain ⟨x,y⟩ := ex e ⟨h₁,h₂.1⟩
    exact lift _ _ ⟨by linarith [h₂.2.1], by linarith⟩ ⟨by linarith, by linarith [h₂.2.2]⟩
      x y (by linarith)
  let block (x : ℂ) := marks.filter (fun i => decide (p i = x))
  let keep (x : ℂ) : Bool := decide (∃ i ∈ marks, p i = x)
  let R (i j : Fin n) := angle (p i) < angle (p j) ∨ (p i = p j ∧ i < j)
  haveI : IsAntisymm (Fin n) R := ⟨fun i j u v => by
    rcases u with h | ⟨h,g⟩ <;> rcases v with k | ⟨k,q⟩
    · exact (h.asymm k).elim
    · rw [k] at h; exact (lt_irrefl _ h).elim
    · rw [h] at k; exact (lt_irrefl _ k).elim
    · exact (g.asymm q).elim⟩
  have ir (i j) (h : R i j) : i ≠ j := by
    rintro rfl
    exact h.elim (lt_irrefl _) (fun e => lt_irrefl _ e.2)
  have raw : marks.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [marks] using hij
  have orig : marks.Pairwise R := raw.imp (fun {i j} e =>
    if h : p i = p j then Or.inr ⟨h,e⟩ else Or.inl (ranked i j e h))
  have hblock (x : ℂ) (i : Fin n) : i ∈ block x ↔ i ∈ marks ∧ p i = x := by simp [block]
  have flat : (boundary.flatMap block).Pairwise R := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => orig.sublist List.filter_sublist, ?_⟩
    apply List.Pairwise.imp_of_mem _ hangle
    intro x y _ _ hxy i hi j hj
    left
    rwa [(hblock _ _ |>.mp hi).2, (hblock _ _ |>.mp hj).2]
  have perm : (boundary.flatMap block).Perm marks := by
    apply (List.perm_ext_iff_of_nodup (flat.imp (fun h => ir _ _ h)) (List.nodup_finRange n)).mpr
    intro i
    simp only [List.mem_flatMap]
    exact ⟨fun ⟨x,_,h⟩ => ((hblock x i).mp h).1, fun hi =>
      ⟨p i,hp.mem_iff.mpr (mem i),(hblock _ _).mpr ⟨hi,rfl⟩⟩⟩
  have hEq := List.eq_of_perm_of_sorted (r := R) perm flat orig
  have hi : left ∈ marks := by simp [marks]
  have hv := mem left
  have hneX : xs ≠ [] := by intro hx; simp [hx] at hv
  have hcy := cyclic_endRemoval_of_shortest (convex_convexHull ℝ S) hccw hp.symm hneX hn he hmin
  have hv' : p left ∈ xs.filter keep := List.mem_filter.mpr ⟨hv, decide_eq_true ⟨left,hi,rfl⟩⟩
  have hn' : xs.filter keep ≠ [] := fun hh => by simp [hh] at hv'
  obtain ⟨bs,hbs,ho⟩ := (hcy.restrict keep hn').expand_blocks block (by
    intro x hx
    obtain ⟨i,hi,heq⟩ : ∃ i ∈ marks, p i = x := by simpa [keep] using (List.mem_filter.mp hx).2
    intro hnil
    have := (hblock x i).mpr ⟨hi,heq⟩
    simp [hnil] at this)
  have hEq' (b : List ℂ) : (b.filter keep).flatMap block = b.flatMap block := by
    induction b with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : ∃ i ∈ marks, p i = x
      · simpa [keep,hx,List.flatMap_cons] using congrArg (block x ++ ·) ih
      · have hnil : block x = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro i h
          exact hx ⟨i,(hblock x i).mp h⟩
        simpa [keep,hx,hnil,List.flatMap_cons] using ih
  rw [hEq' boundary,hEq] at ho
  refine ⟨bs.flatten,ho,time_sorted_of_visit_blocks (marksVisit := xs.filter keep) p ?_ List.filter_sublist hn⟩
  apply hbs.imp
  intro ms x h i hi
  exact ((hblock x i).mp (h.mem_iff.mp hi)).2

end Bellman.RightPilot
