import Bellman.Geometry.Perturb

open Set
open scoped Classical
namespace Bellman.Geometry
open Bellman.SO2

/-- Split labels at a common supporting direction into the two legal
endpoint blocks. Repeated labels at the same endpoint retain their order. -/
theorem perturb_edge_blocks {α : Type*} {K S : Set ℂ} (hS : S.Finite)
    (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ) {t ρ : ℝ} (hρ : 0 < ρ)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hxs : SupportsOn S (cis t) x) (hys : SupportsOn S (cis t) y)
    (hxy : dot (Complex.I * cis t) x < dot (Complex.I * cis t) y)
    (point : α → ℂ) (ls rs : List α) (hn : (ls ++ rs).Nodup)
    (hl : ∀ i ∈ ls, point i = x) (hr : ∀ i ∈ rs, point i = y) :
    ∃ f : α → ℝ, (ls ++ rs).Pairwise (fun i j => f i < f j) ∧
      ∀ i ∈ ls ++ rs, |f i - t| < ρ ∧ StrictSupportOn S (cis (f i)) (point i) := by
  classical
  obtain ⟨δ,hδ,hd⟩ := expose_support_edge_ends hS he hx hy hxs hys hxy
  let ε := min δ ρ / 2
  have hε : 0 < ε := half_pos (lt_min hδ hρ)
  have hεδ : ε < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hερ : ε < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  let ang := fun i => if point i = x then t-ε else t+ε
  have hne : y ≠ x := fun h => hxy.ne (congrArg (dot (Complex.I * cis t)) h.symm)
  have ha : ∀ i ∈ ls, ang i = t-ε := fun i hi => by simp [ang, hl i hi]
  have hb : ∀ i ∈ rs, ang i = t+ε := fun i hi => by simp [ang, hr i hi, hne]
  have hs : (ls ++ rs).Pairwise (fun i j => ang i ≤ ang j) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_of_forall_mem_list (fun i hi j hj => by rw [ha i hi, ha j hj])
    · exact List.pairwise_of_forall_mem_list (fun i hi j hj => by rw [hb i hi, hb j hj])
    · intro i hi j hj
      rw [ha i hi, hb j hj]
      linarith
  have hp : ∀ i ∈ ls ++ rs, StrictSupportOn S (cis (ang i)) (point i) := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rw [ha i hi, hl i hi]
      exact (hd ε ⟨hε,hεδ⟩).1
    · rw [hb i hi, hr i hi]
      exact (hd ε ⟨hε,hεδ⟩).2
  have hlo : ∀ i ∈ ls ++ rs, t-ρ < ang i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rw [ha i hi]; linarith
    · rw [hb i hi]; linarith
  obtain ⟨f,hf,hf'⟩ := perturb_strict_contacts hS point ang (ls++rs) hn hs hp (t-ρ) hlo
  refine ⟨f,hf,fun i hi => ⟨?_,(hf' i hi).2.2⟩⟩
  rw [abs_lt]
  have h := hf' i hi
  have hhi : ang i < t+ρ := by
    rcases List.mem_append.mp hi with hi | hi
    · rw [ha i hi]; linarith
    · rw [hb i hi]; linarith
  constructor <;> linarith


/-- Realize a common-angle supporting edge with both endpoint label blocks
in the geometric traversal. The cyclic cut lies strictly outside the angle. -/
theorem cyclic_edge_blocks {α : Type*} {xs : List ℂ}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut t : ℝ} (ht : t ∈ Ioo cut (cut+2*Real.pi))
    (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    {x y : ℂ} (hx : x ∈ xs) (hy : y ∈ xs)
    (hxs : SupportsOn {x | x ∈ xs} (cis t) x)
    (hys : SupportsOn {x | x ∈ xs} (cis t) y)
    (hxy : dot (Complex.I * cis t) x < dot (Complex.I * cis t) y)
    (point : α → ℂ) (ls rs : List α) (hn' : (ls ++ rs).Nodup)
    (hl : ∀ i ∈ ls, point i = x) (hr : ∀ i ∈ rs, point i = y) (hne : ls++rs ≠ []) :
    ∃ order : List α, CyclicEndRemoval (ls++rs) order ∧
      ∃ bs : List (List α), order = bs.flatten ∧
        List.Forall₂ (fun ms v => ms.Perm ((ls++rs).filter (fun i => decide (point i = v))))
          bs (xs.filter (fun v => decide (∃ i ∈ ls++rs, point i = v))) := by
  classical
  let ρ := min (t-cut) (cut+2*Real.pi-t) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  obtain ⟨f,hf,hf'⟩ := perturb_edge_blocks (List.finite_toSet xs) he hρ hx hy
    hxs hys hxy point ls rs hn' hl hr
  apply cyclic_marked_traversal hn he hmin hcut point f
  · intro i hi
    have hpi : point i ∈ xs := by
      rcases List.mem_append.mp hi with hi | hi
      · rw [hl i hi]; exact hx
      · rw [hr i hi]; exact hy
    have hab := abs_lt.mp (hf' i hi).1
    have h₁ := min_le_left (t-cut) (cut+2*Real.pi-t)
    have h₂ := min_le_right (t-cut) (cut+2*Real.pi-t)
    have hm : ρ * 2 = min (t-cut) (cut+2*Real.pi-t) := by dsimp [ρ]; ring
    have h₃ : ρ ≤ t-cut := by linarith only [h₁,hρ,hm]
    have h₄ : ρ ≤ cut+2*Real.pi-t := by linarith only [h₂,hρ,hm]
    exact ⟨hpi, ⟨by linarith only [hab.1,h₃], by linarith only [hab.2,h₄]⟩, (hf' i hi).2⟩
  · exact hf
  · exact hne
end Bellman.Geometry
