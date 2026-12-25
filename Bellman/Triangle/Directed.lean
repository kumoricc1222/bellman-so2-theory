import Bellman.Triangle.ProfileCertificate
import Bellman.Triangle.FixedMask

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Changing the starting position on an ordered contour, including an
interior or partial-atom position, subtracts its value at both endpoints. -/
def rebase (P : List ℂ → ℝ → ℂ) (origin : ℂ) (p : List ℂ) (t : ℝ) : ℂ :=
  P p t - origin

theorem rebase_chord (P : List ℂ → ℝ → ℂ) (origin : ℂ) (p q : List ℂ) (u v : ℝ) :
    rebase P origin q v - rebase P origin p u = P q v - P p u := by
  unfold rebase
  abel

theorem TraceBlock.total {boundary p q tail : List ℂ}
    (h : TraceBlock boundary p q tail) (μ : Measure Ω) (F : ℂ → Ω → ℂ)
    (bal : G μ F boundary = 0) :
    G μ F tail = G μ F q - G μ F p := by
  obtain ⟨l,r,a,b,d,e,_,perm,sp,sq⟩ := h
  rw [e] at bal
  have shift (x y : List ℂ) (s : ShiftCut l r x y) :
      G μ F y = G μ F x + G μ F l := by
    rcases s with h|h
    · rw [h]
      simp only [G,List.map_append,List.sum_append]
      abel
    · rw [h]
      simp only [G,List.map_append,List.sum_append] at bal ⊢
      rw [eq_neg_of_add_eq_zero_right bal]
      abel
  rw [shift _ _ sp,shift _ _ sq]
  have eq : G μ F b = G μ F tail := (perm.map _).sum_eq
  rw [← eq]
  simp only [G,List.map_append,List.sum_append]
  abel

/-- A directed incidence test is exact for every compatible source
distribution, not only the two endpoints selected in the existence proof. -/
theorem Located.value {xs p s : List ℂ} {c u : ℝ}
    (h : Located (nodes xs) c p s u) (hp : (p++s).Perm xs)
    (μ : Measure Ω) (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ)
    (hi : ∀ x ∈ xs, Integrable (F x) μ)
    (hs : ∀ᵐ w ∂μ, θ w ∈ Ioc c (c+2*Real.pi) ∧
      (xs.map (fun z => F z w)).sum = V w ∧
      ∀ z ∈ xs, F z w ≠ 0 → SupportsOn (nodes xs) (cis (θ w)) z) :
    G μ F p = profile μ c θ V F p u := by
  have eq : nodes xs = {x | x ∈ p++s} := Set.ext (fun _ => hp.mem_iff.symm)
  apply separated_integral μ eq h.1 θ V F hi
  filter_upwards [hs] with w hw
  exact ⟨hw.1,(hp.map _).sum_eq.trans hw.2.1,hw.2.2⟩

namespace Forest
variable (T : Forest)

/-- Per traversal, for the SAME allocation, the geometric test and the
true tail test imply each other. No bound on an impossible extra chord. -/
theorem directed_iff {xs : List ℂ} (short : shortest xs)
    (c : ℝ) (hc : ∀ x ∈ xs, ¬ StrictSupportOn (nodes xs) (cis c) x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn (nodes xs) (T.ray w) x) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    let P := profile ν c (liftAngle c ∘ T.ray) T.ray (T.load a)
    (∀ m, 0 < m → m < xs.length → ‖G ν (T.load a) (xs.drop m)‖ ≤ 1) ↔
      ∀ m, 0 < m → m < xs.length →
        ∀ boundary p q s d u v, boundary.Perm xs → OrientedBoundary boundary →
          boundary = p ++ s → boundary = q ++ d →
          u ∈ Icc c (c+2*Real.pi) → v ∈ Icc c (c+2*Real.pi) →
          TraceBlock boundary p q (xs.drop m) →
          Located (nodes xs) c p s u → Located (nodes xs) c q d v →
          ‖P q v - P p u‖ ≤ 1 := by
  intro ν P
  obtain ⟨nd,he,hmin⟩ := short
  obtain ⟨bal,src⟩ := T.source_geometry c μ hu a hi hs
  constructor
  · intro low m hm hml b p q s d u v hb _ hp hq _ _ tr lu lv
    have eu := lu.value (hp ▸ hb) ν (liftAngle c ∘ T.ray) T.ray (T.load a) hi src
    have ev := lv.value (hq ▸ hb) ν (liftAngle c ∘ T.ray) T.ray (T.load a) hi src
    have hz : G ν (T.load a) b = 0 := ((hb.map _).sum_eq).trans bal
    have h := low m hm hml
    rw [tr.total ν (T.load a) hz,eu,ev] at h
    exact h
  · intro bound m hm hml
    obtain ⟨b,p,q,s,d,u,v,hb,ho,hp,hq,h1,h2,tr,lu,lv,eq⟩ :=
      T.source_chord_at nd (fun _ hz => he.subset hz) hmin c hc μ hu a hi hs m hm hml.le
    change ‖G (μ.prod Measure.count) (T.load a) (xs.drop m)‖ ≤ 1
    dsimp only at eq
    rw [eq]
    exact bound m hm hml b p q s d u v hb ho hp hq h1 h2 tr lu lv

end Forest
end Bellman.General
