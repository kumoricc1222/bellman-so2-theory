import Bellman.Triangle.AngularSplit
import Bellman.Triangle.Chord
import Bellman.Certification.Angular

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

/-- A source lives on the lifted circle (cut,cut+2π]. At a split or
at the seam only its actual allocation to the initial block is included. -/
def profile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cut : ℝ) (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ)
    (pre : List ℂ) (t : ℝ) : ℂ :=
  ∫ w, (if θ w = t ∨ θ w = cut+2*Real.pi then (pre.map (fun x => F x w)).sum
        else if θ w < t then V w else 0) ∂μ

theorem g_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℂ → Ω → ℂ) (pre : List ℂ) (hi : ∀ x ∈ pre, Integrable (F x) μ) :
    G μ F pre = ∫ w, (pre.map (fun x => F x w)).sum ∂μ := by
  have aux (xs : List ℂ) (h : ∀ x ∈ xs, Integrable (F x) μ) :
      Integrable (fun w => (xs.map (fun x => F x w)).sum) μ := by
    induction xs with
    | nil => simpa using (integrable_zero _ ℂ μ)
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  induction pre with
  | nil => simp [G]
  | cons a xs ih =>
    have ht := fun x (hx : x ∈ xs) => hi x (List.mem_cons_of_mem _ hx)
    simp only [G,List.map_cons,List.sum_cons,integral_add (hi a List.mem_cons_self) (aux xs ht)]
    rw [← ih ht]
    rfl

/-- The lifted support windows on either side must face the specified
cut. Merely meeting some edge across the partition is insufficient. -/
def Separates (S : Set ℂ) (cut : ℝ) (pre post : List ℂ) (t : ℝ) : Prop :=
  (∀ z ∈ pre, ∀ u ∈ Ioo cut (cut+2*Real.pi), SupportsOn S (cis u) z → u ≤ t) ∧
  (∀ z ∈ post, ∀ u ∈ Ioo cut (cut+2*Real.pi), SupportsOn S (cis u) z → t ≤ u)

theorem separated_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℂ} {pre post : List ℂ} {cut t : ℝ}
    (hS : S = {x | x ∈ pre ++ post}) (sep : Separates S cut pre post t) :
      ∀ (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ),
        (∀ z ∈ S, Integrable (F z) μ) →
        (∀ᵐ w ∂μ, θ w ∈ Ioc cut (cut+2*Real.pi) ∧
          ((pre++post).map (fun z => F z w)).sum = V w ∧
          ∀ z ∈ S, F z w ≠ 0 → SupportsOn S (cis (θ w)) z) →
        G μ F pre = profile μ cut θ V F pre t := by
  obtain ⟨left,right⟩ := sep
  have eq : S = {x | x ∈ pre} ∪ {x | x ∈ post} := by rw [hS]; ext z; simp
  rw [eq] at left right ⊢
  intro θ V F hi h
  rw [g_integral μ F pre (fun z hz => hi z (.inl hz))]
  apply integral_congr_ae
  filter_upwards [h] with w hw
  obtain ⟨hw,hs,hp⟩ := hw
  simp only [List.map_append,List.sum_append] at hs
  split_ifs with h₁ h₂
  · rfl
  · have hu : θ w ∈ Ioo cut (cut+2*Real.pi) := ⟨hw.1,lt_of_le_of_ne hw.2
      (fun heq => h₁ (.inr heq))⟩
    have z : (post.map (fun x => F x w)).sum = 0 := by
      apply List.sum_eq_zero
      intro f hf
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hf
      apply Classical.byContradiction
      intro hne
      exact not_le_of_gt h₂ (right p hp' (θ w) hu (hp p (.inr hp') hne))
    rwa [z,add_zero] at hs
  · have hu : θ w ∈ Ioo cut (cut+2*Real.pi) := ⟨hw.1,lt_of_le_of_ne hw.2
      (fun heq => h₁ (.inr heq))⟩
    apply List.sum_eq_zero
    intro f hf
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hf
    apply Classical.byContradiction
    intro hne
    exact h₁ (.inl ((left p hp' (θ w) hu (hp p (.inl hp') hne)).antisymm (le_of_not_gt h₂)))

/-- Realize a cut for a whole initial normal block. Interior atoms and
atoms at the chosen seam retain the endpoint allocation of each source.
No diffuse-source approximation or independence of tied sources is used. -/
theorem profile_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S K : Set ℂ} {pre post : List ℂ} (hS : S = {x | x ∈ pre ++ post})
    (nd : (pre ++ post).Nodup) (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ)
    {cut : ℝ} (hc : ∀ x ∈ S, ¬ StrictSupportOn S (cis cut) x)
    (angle : ℂ → ℝ) (rep : ∀ x ∈ S, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn S (cis (angle x)) x)
    (ord : (pre ++ post).Pairwise (fun x y => angle x < angle y))
    {x y : ℂ} (hx : x ∈ pre) (hy : y ∈ post)
    {l r : ℝ} (hl : l ∈ Ioo cut (cut+2*Real.pi)) (hr : r ∈ Ioo cut (cut+2*Real.pi))
    (hlx : dot (cis l) x = support S (cis l))
    (hry : dot (cis r) y = support S (cis r)) :
    ∃ t ∈ Icc l r, ∃ a ∈ pre, ∃ b ∈ post, a ≠ b ∧
      (∀ z ∈ S, dot (cis t) z = support S (cis t) ↔ z = a ∨ z = b) ∧
      Separates S cut pre post t ∧
      ∀ (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ),
        (∀ z ∈ S, Integrable (F z) μ) →
        (∀ᵐ w ∂μ, θ w ∈ Ioc cut (cut+2*Real.pi) ∧
          ((pre++post).map (fun z => F z w)).sum = V w ∧
          ∀ z ∈ S, F z w ≠ 0 → SupportsOn S (cis (θ w)) z) →
        G μ F pre = profile μ cut θ V F pre t := by
  let A := {x | x ∈ pre}
  let B := {x | x ∈ post}
  have eq : S = A ∪ B := by rw [hS]; ext z; simp [A,B]
  have dis : Disjoint A B := disjoint_left.mpr fun z hz hz' =>
    (List.nodup_append.mp nd).2.2 hz hz'
  rw [eq] at he hc rep hlx hry ⊢
  obtain ⟨t,ht,a,ha,b,hb,hn,edge,left,right⟩ :=
    angular_split (List.finite_toSet pre) (List.finite_toSet post) dis he hc angle rep
      (List.pairwise_append.mp ord).2.2 hx hy hl hr hlx hry
  have sep : Separates (A ∪ B) cut pre post t := ⟨left,right⟩
  exact ⟨t,ht,a,ha,b,hb,hn,edge,sep,separated_integral μ (eq.symm.trans hS) sep⟩

end Bellman.General
