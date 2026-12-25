import Bellman.Triangle.ProfileWork

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General.Forest

/-- One origin and one nonnegative allocation, fixed before choosing a
prefix. An envelope may contain additional cut pairs. Only coverage and
the actual chord bound are required. -/
def ProfileCertificate (T : Forest) (M : ℝ) (xs : List ℂ) : Prop :=
  ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ M ≤ μ.real univ ∧ (∀ᵐ q ∂μ, ‖q‖ = 1) ∧
    ∃ a : ℂ × Fin 3 → ℂ → ℝ,
      (∀ x ∈ xs, Measurable (fun w => a w x)) ∧
      (∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count)) ∧
      (∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
        (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, 0 ≤ a w x ∧
          (a w x ≠ 0 → SupportsOn (nodes xs) (T.ray w) x)) ∧
      ∃ c, (∀ x ∈ xs, ¬ StrictSupportOn (nodes xs) (cis c) x) ∧
        ∀ m, 0 < m → m < xs.length →
          ∀ boundary p q s d u v, boundary.Perm xs → OrientedBoundary boundary →
            boundary = p ++ s → boundary = q ++ d →
            u ∈ Icc c (c+2*Real.pi) → v ∈ Icc c (c+2*Real.pi) →
            TraceBlock boundary p q (xs.drop m) →
            Located (nodes xs) c p s u → Located (nodes xs) c q d v →
            let P := profile (μ.prod Measure.count) c (liftAngle c ∘ T.ray) T.ray (T.load a)
            ‖P q v - P p u‖ ≤ 1

theorem profile_bound (T : Forest) {M : ℝ} {xs : List ℂ}
    (fullK : full (convexHull ℝ (nodes xs))) (short : shortest xs)
    (cert : T.ProfileCertificate M xs) : M*T.m (nodes xs) ≤ chainLength xs := by
  obtain ⟨x,hx,_⟩ := full_generators fullK
  have e : (nodes xs).Nonempty := ⟨x,hx⟩
  obtain ⟨nd,he,hmin⟩ := short
  have ext : ∀ z ∈ xs, z ∈ (convexHull ℝ (nodes xs)).extremePoints ℝ :=
    fun z hz => he.subset hz
  obtain ⟨μ,hf,hm,hu,a,_,hi,hs,c,hc,bound⟩ := cert
  letI : IsFiniteMeasure μ := hf
  have h := hs.mono (fun w hw => And.intro hw.1 (fun z hz => (hw.2 z hz).2))
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  let F := T.load a
  let pair := fun z => (z,∫ w, F z w ∂ν)
  obtain ⟨bal,work⟩ := T.profile_work e μ hu a hi h
  have cuts := T.source_chord_at nd ext hmin c hc μ hu a hi h
  have pref : ∀ m, 1 ≤ m → m < (xs.map pair).length →
      ‖totalForce ((xs.map pair).take m)‖ ≤ 1 := by
    intro m hm hl
    rw [List.length_map] at hl
    obtain ⟨b,p,q,s,d,u,v,perm,ord,hp,hq,hu',hv,tr,lu,lv,eq⟩ := cuts m hm hl.le
    have hb := bound m hm hl b p q s d u v perm ord hp hq hu' hv tr lu lv
    dsimp only at hb eq
    rw [← eq] at hb
    have hzero : G ν F xs = 0 := by
      simpa only [G,totalForce,List.map_map,Function.comp_def,F,ν] using bal
    have hz : G ν F (xs.take m) + G ν F (xs.drop m) = 0 := by
      simp only [G,← List.sum_append,← List.map_append,List.take_append_drop]
      exact hzero
    simp only [totalForce,← List.map_take,List.map_map,Function.comp_def,pair]
    change ‖G ν F (xs.take m)‖ ≤ 1
    rw [eq_neg_of_add_eq_zero_left hz,norm_neg]
    exact hb
  have estimate := balanced_work_le (xs.map pair) bal pref
  have final : totalWork (xs.map pair) ≤ chainLength xs := by
    simpa [pair,Function.comp_def] using estimate
  exact (mul_le_mul_of_nonneg_right hm (T.nonneg (compact_nodes xs) e)).trans
    (work.trans final)

/-- A contour proof for each shortest positive-area extreme traversal
implies a lower bound against all rectifiable escaping paths. -/
theorem profile_lower (T : Forest) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs → T.ProfileCertificate M xs) :
    T.R*M ≤ T.E :=
  T.lower_E hm (fun xs f s => T.profile_bound f s (h xs f s))

end Bellman.General.Forest
