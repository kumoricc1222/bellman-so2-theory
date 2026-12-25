import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace Bellman.Calibration

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (μ : Measure ℝ) (f : ℝ → V)

/-- The cumulative force at a partially traversed atom. The same fraction
is used for the entire vector at that angle. -/
def partialProfile (t s : ℝ) : V :=
  (∫ x in Iio t, f x ∂μ) + s • (∫ x in {t}, f x ∂μ)

variable [CompleteSpace V] in
theorem atom_force (t : ℝ) :
    (∫ x in {t}, f x ∂μ) = μ.real {t} • f t :=
  integral_singleton f t

theorem partialProfile_zero (t : ℝ) :
    partialProfile μ f t 0 = ∫ x in Iio t, f x ∂μ := by
  simp [partialProfile]

theorem partialProfile_one (hf : Integrable f μ) (t : ℝ) :
    partialProfile μ f t 1 = ∫ x in Iic t, f x ∂μ := by
  have he : Iio t ∪ {t} = Iic t := by ext x; simp
  rw [← he, setIntegral_union (by exact disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton _) hf.integrableOn hf.integrableOn]
  simp [partialProfile]

theorem partialProfile_same (t s r : ℝ) :
    partialProfile μ f t r - partialProfile μ f t s =
      (r-s) • (∫ x in {t}, f x ∂μ) := by
  unfold partialProfile
  module

/-- Traversing two different cuts includes the unused fraction at the first
atom, the open interval, and the used fraction at the second atom. -/
theorem partialProfile_forward (hf : Integrable f μ) {t u : ℝ} (htu : t < u)
    (s r : ℝ) :
    partialProfile μ f u r - partialProfile μ f t s =
      (1-s) • (∫ x in {t}, f x ∂μ) + (∫ x in Ioo t u, f x ∂μ) +
        r • (∫ x in {u}, f x ∂μ) := by
  have he : Iio u = (Iio t ∪ {t}) ∪ Ioo t u := by
    ext x
    simp only [mem_Iio, mem_union, mem_singleton_iff, mem_Ioo]
    constructor
    · intro hx
      rcases lt_trichotomy x t with h|h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h,hx⟩
    · rintro ((h|h)|⟨_,h⟩)
      · exact h.trans htu
      · exact h ▸ htu
      · exact h
  have hd : Disjoint (Iio t ∪ {t}) (Ioo t u) := by
    rw [disjoint_left]
    rintro x (hx|hx) ⟨hy,_⟩
    · exact (not_lt_of_ge hy.le) hx
    · have : x = t := mem_singleton_iff.mp hx
      exact (ne_of_gt hy) this
  have hi : (∫ x in Iio u, f x ∂μ) =
      (∫ x in Iio t, f x ∂μ) + (∫ x in {t}, f x ∂μ) +
        (∫ x in Ioo t u, f x ∂μ) := by
    rw [he, setIntegral_union hd measurableSet_Ioo hf.integrableOn hf.integrableOn,
      setIntegral_union (disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton _) hf.integrableOn hf.integrableOn]
  unfold partialProfile
  rw [hi]
  module


private theorem split_right {t u : ℝ} (h : t < u) :
    Ioc t u = Ioo t u ∪ {u} := by
  ext x
  simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ⟨a,b⟩
    rcases b.eq_or_lt with e|e
    · exact Or.inr e
    · exact Or.inl ⟨a,e⟩
  · rintro (⟨a,b⟩|rfl)
    · exact ⟨a,b.le⟩
    · exact ⟨h,le_rfl⟩

theorem interval_force_split (hf : Integrable f μ) {t u : ℝ} (h : t < u) :
    (∫ x in Ioc t u, f x ∂μ) = (∫ x in Ioo t u, f x ∂μ) +
      (∫ x in {u}, f x ∂μ) := by
  rw [split_right h, setIntegral_union
    (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _)
    hf.integrableOn hf.integrableOn]

/-- The two complementary partially traversed arcs of a circle of period d-c.
The seam lies outside the two cuts, and the period is represented by (c,d].
Each endpoint's two fractions are complementary. -/
theorem circular_force_complement (hf : Integrable f μ) {c t u d : ℝ}
    (hct : c < t) (htu : t < u) (hud : u ≤ d) (s r : ℝ) :
    ((1-s) • (∫ x in {t}, f x ∂μ) + (∫ x in Ioo t u, f x ∂μ) +
      r • (∫ x in {u}, f x ∂μ)) +
    ((1-r) • (∫ x in {u}, f x ∂μ) + (∫ x in Ioc u d, f x ∂μ) +
      (∫ x in Ioo c t, f x ∂μ) + s • (∫ x in {t}, f x ∂μ)) =
      ∫ x in Ioc c d, f x ∂μ := by
  have h₁ : Ioc c t ∪ Ioc t u = Ioc c u := Ioc_union_Ioc_eq_Ioc hct.le htu.le
  have h₂ : Ioc c u ∪ Ioc u d = Ioc c d :=
    Ioc_union_Ioc_eq_Ioc (hct.le.trans htu.le) hud
  have disj {a b e : ℝ} : Disjoint (Ioc a b) (Ioc b e) := by
    rw [disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hi : (∫ x in Ioc c d, f x ∂μ) =
      ((∫ x in Ioo c t, f x ∂μ) + (∫ x in {t}, f x ∂μ)) +
      ((∫ x in Ioo t u, f x ∂μ) + (∫ x in {u}, f x ∂μ)) +
      (∫ x in Ioc u d, f x ∂μ) := by
    rw [← h₂, setIntegral_union disj measurableSet_Ioc hf.integrableOn hf.integrableOn,
      ← h₁, setIntegral_union disj measurableSet_Ioc hf.integrableOn hf.integrableOn,
      interval_force_split μ f hf hct, interval_force_split μ f hf htu]
  rw [hi]
  module


/-- At a common angle all sources share the same fraction. -/
theorem common_atom_fraction {ι : Type*} [Fintype ι]
    (g : ι → ℝ → V) (hg : ∀ i, Integrable (g i) μ) (t s : ℝ) :
    s • (∫ x in {t}, ∑ i, g i x ∂μ) =
      ∑ i, s • (∫ x in {t}, g i x ∂μ) := by
  rw [integral_finset_sum _ (fun i _ => (hg i).integrableOn), Finset.smul_sum]

/-- Independent fractions at the same angle cannot in general be replaced
by one common fraction. Their values are bounded by the sum of the
individual norm bounds. -/
theorem independent_atom_bound {ι : Type*} [Fintype ι]
    (g : ι → ℝ → V) (t : ℝ) (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) :
    ‖∑ i, s i • (∫ x in {t}, g i x ∂μ)‖ ≤
      ∑ i, ‖∫ x in {t}, g i x ∂μ‖ := by
  calc
    _ ≤ ∑ i, ‖s i • (∫ x in {t}, g i x ∂μ)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hs i).2

/-- At coincident cuts the direct arc uses only the difference of the
fractions; the complementary arc includes all other mass. -/
theorem coincident_cut_complement (hf : Integrable f μ) {c t d : ℝ}
    (hct : c < t) (htd : t ≤ d) (s r : ℝ) :
    (r-s) • (∫ x in {t}, f x ∂μ) +
      ((1-r+s) • (∫ x in {t}, f x ∂μ) +
        (∫ x in Ioo c t, f x ∂μ) + (∫ x in Ioc t d, f x ∂μ)) =
      ∫ x in Ioc c d, f x ∂μ := by
  have he : Ioc c t ∪ Ioc t d = Ioc c d := Ioc_union_Ioc_eq_Ioc hct.le htd
  have hd : Disjoint (Ioc c t) (Ioc t d) := by
    rw [disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  rw [← he, setIntegral_union hd measurableSet_Ioc hf.integrableOn hf.integrableOn,
    interval_force_split μ f hf hct]
  module

end Bellman.Calibration




