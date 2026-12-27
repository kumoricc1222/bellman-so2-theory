import Bellman.RightPilot.Arc24.Tail.Geometry.Angles
import Bellman.RightPilot.Arc25.GeometryVisits

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Arc25.Gap Continue25.Contact
noncomputable section

private theorem extend_tail_marks {z cut : ℝ} {xs : List ℂ} {v : Fin 22 → ℂ}
    (h : MarkSupport z cut xs v) (k : ℕ) :
    ∃ p : Whole k → ℂ, (∀ a, p (.inl a) = v a) ∧
      ∀ i, p i ∈ xs ∧ SupportsOn {y | y ∈ xs}
        (cis (cut + angleAt z k i)) (p i) := by
  have hne := List.ne_nil_of_mem (h.point 0).1
  choose w hw using fun i => max_point hne (cis (cut + angleAt z k i))
  refine ⟨Sum.elim v (fun t => w (.inr t)),fun _ => rfl,?_⟩
  rintro (a|t)
  · exact h.point a
  · exact hw (.inr t)

private theorem tail_chronology {z cut : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {k : ℕ} (v : Whole k → ℂ)
    (hv : ∀ x, v x ∈ xs ∧ SupportsOn {y | y ∈ xs} (cis (cut+angleAt z k x)) (v x))
    (hedge : dot (Complex.I*cis cut) (v (lastMark k)) <
      dot (Complex.I*cis cut) (v (firstMark k))) :
    Chronology (markTimes xs v) (sourceTimes xs v) := by
  classical
  obtain ⟨inner,hmem,hrank⟩ := ranked_circle k
  let circle := firstMark k :: (inner ++ [lastMark k])
  let θ := fun x => cut + angleAt z k x
  have hf : θ (firstMark k) = cut := by change cut + 0 = cut; rw [add_zero]
  have hl : θ (lastMark k) = cut + 2*Real.pi := rfl
  have hmono : circle.Pairwise (fun i j => θ i < θ j) :=
    hrank.imp fun {i j} h => add_lt_add_left (angleAt_mono lo hi h) cut
  obtain ⟨order,hcy,bs,ho,hbs⟩ := cyclic_weak_marked_traversal hn he hmin v θ hf hl
    (inner := inner) (fun i _ => hv i) hmono hedge
  refine ⟨fun _ => rfl,circle,order,hcy,?_,hmem,hrank⟩
  have heq (i : Whole k) :
      mergedTime (markTimes xs v) (sourceTimes xs v) i = xs.idxOf (v i) := by
    cases i <;> rfl
  simp_rw [heq,ho]
  refine time_sorted_of_visit_blocks (marksVisit := xs.filter
    (fun x => decide (∃ i ∈ circle, v i = x))) v ?_ List.filter_sublist hn
  apply hbs.imp
  intro ms x h i hi'
  exact of_decide_eq_true (List.mem_filter.mp (h.mem_iff.mp hi')).2

/-- Every mesh uses the same extreme-vertex chain, with support visits in
the order required by the split S24 windows. -/
theorem geometric_visits {z cut : ℝ} (lo : 207/1000 ≤ z) (hi : z ≤ threshold)
    {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {v : Fin 22 → ℂ} (h : MarkSupport z cut xs v) (k : ℕ) :
    ∃ τ : Visit k, (∀ t, τ t ≤ xs.length-1) ∧
      SupportsVisits z (unturn (cut-frameAngle z) '' {y | y ∈ xs}) (reframe z cut xs) k τ ∧
      Chronology (fun a => xs.idxOf (v a)) τ := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi,threshold_spec.1.2]⟩
  obtain ⟨p,hm,hp⟩ := extend_tail_marks h k
  have hedge : dot (Complex.I*cis cut) (p (lastMark k)) <
      dot (Complex.I*cis cut) (p (firstMark k)) := by
    rw [lastMark,firstMark,hm,hm]
    exact h.edge
  have hc := tail_chronology lo hi hn he hmin p hp hedge
  have hσ : markTimes xs p = fun a => xs.idxOf (v a) := by
    funext a
    rw [markTimes,hm]
  rw [hσ] at hc
  refine ⟨sourceTimes xs p,?_,?_,hc⟩
  · intro t
    exact Nat.le_sub_one_of_lt (List.idxOf_lt_length (hp (includeSource t)).1)
  · apply supportsVisits_of_marked_max hz (σ := fun i => xs.idxOf (v i)) hc.atomic
    · intro i
      exact reframe_max hz (h.point i)
    · intro d i j
      exact reframe_max hz (hp (.inr (d,i,j)))

end
end Bellman.RightPilot.Arc24.Tail
