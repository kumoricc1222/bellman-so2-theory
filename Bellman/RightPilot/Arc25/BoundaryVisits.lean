import Bellman.RightPilot.Arc25.RankedCircle
import Bellman.RightPilot.Arc25.MarkAngles

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def angleAt (z : ℝ) (k : ℕ) : Whole k → ℝ
  | .inl a => markAngle z a
  | .inr (d,i,j) => movingAngle z j (phase z k d i)

theorem angleAt_mono {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {k : ℕ} {x y : Whole k} (h : mergedRank k x < mergedRank k y) :
    angleAt z k x < angleAt z k y := by
  have hc := cell_le h.le
  rw [merged_eq,merged_eq] at h
  have hs := markAngle_sorted lo hi
  rcases x with a|⟨d,i,j⟩ <;> rcases y with b|⟨e,n,l⟩
  · apply hs (show a < b from ?_)
    change a.val+1 ≤ b.val+1 at hc
    change (a.val+1)*(k+2)+0 < (b.val+1)*(k+2)+0 at h
    have hn : a.val ≠ b.val := by intro he; rw [he] at h; exact (lt_irrefl _) h
    omega
  · have hab : a ≤ gapLeft e l := by
      change a.val+1 ≤ gapPos e l at hc
      change a.val ≤ gapPos e l - 1
      omega
    exact (hs.monotone hab).trans_lt (phase_between lo hi k e n l).1
  · have hab : gapRight d j ≤ b := by
      change gapPos d j ≤ b.val+1 at hc
      change gapPos d j*(k+2)+(i.val+1) < (b.val+1)*(k+2)+0 at h
      have hn : gapPos d j ≠ b.val+1 := by intro he; rw [he] at h; omega
      change gapPos d j ≤ b.val
      omega
    exact (phase_between lo hi k d i j).2.trans_le (hs.monotone hab)
  · change gapPos d j ≤ gapPos e l at hc
    rcases hc.eq_or_lt with he|ht
    · obtain ⟨rfl,rfl⟩ := slots_unique d e j l he
      change gapPos d j*(k+2)+(i.val+1) < gapPos d j*(k+2)+(n.val+1) at h
      exact movingAngle_phase_sorted lo hi k d j (show i < n by omega)
    · have hab : gapRight d j ≤ gapLeft e l := by
        change gapPos d j ≤ gapPos e l-1
        omega
      exact ((phase_between lo hi k d i j).2.trans_le (hs.monotone hab)).trans
        (phase_between lo hi k e n l).1

def markTimes {k : ℕ} (xs : List ℂ) (v : Whole k → ℂ) (a : Fin 22) :=
  xs.idxOf (v (.inl a))

def sourceTimes {k : ℕ} (xs : List ℂ) (v : Whole k → ℂ) : Visit k :=
  fun t => xs.idxOf (v (includeSource t))

/-- Use the actual vertex times of a shortest extreme-vertex traversal.
The order of coincident marks is needed only within its zero-length blocks. -/
theorem boundary_chronology {z cut : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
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

end
end Bellman.RightPilot.Arc25.Gap
