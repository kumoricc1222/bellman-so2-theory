import Bellman.Triangle.Pushforward
import Bellman.Triangle.TraceMask
import Bellman.Triangle.Certified

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- A full convex hull already contains three noncollinear generators. -/
theorem full_generators {S : Set ℂ} (h : full (convexHull ℝ S)) : full S := by
  by_contra bad
  obtain ⟨a,ha,b,hb,c,hc,ne⟩ := h
  have extend (x y : ℂ) (hz : ∀ z ∈ S, det (y-x) (z-x) = 0) :
      ∀ z ∈ convexHull ℝ S, det (y-x) (z-x) = 0 := by
    apply show convexHull ℝ S ⊆ {z | det (y-x) (z-x) = 0} from convexHull_min hz ?_
    intro u hu v hv t s _ _ hts
    change det (y-x) (u-x) = 0 at hu
    change det (y-x) (v-x) = 0 at hv
    change det (y-x) (t • u + s • v - x) = 0
    rw [show t • u + s • v - x = t • (u-x) + s • (v-x) by
      rw [smul_sub,smul_sub]; have h' : t • x + s • x = x := by rw [← add_smul,hts,one_smul]
      conv => lhs; rhs; rw [← h']
      abel]
    simp only [det,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hu hv ⊢
    linear_combination t * hu + s * hv
  have cyc (x y z : ℂ) : det (y-x) (z-x) = det (z-y) (x-y) := by
    simp [det]; ring
  apply ne
  apply extend a b _ c hc
  intro z hz
  rw [cyc]
  apply extend b z _ a ha
  intro x hx
  rw [cyc]
  apply extend z x _ b hb
  intro y hy
  by_contra hn
  exact bad ⟨z,hz,x,hx,y,hy,hn⟩

theorem list_work_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℂ → Ω → ℂ) (xs : List ℂ)
    (hi : ∀ x ∈ xs, Integrable (F x) μ) :
    Integrable (fun w => (xs.map (fun x => dot (F x w) x)).sum) μ ∧
    totalWork (xs.map fun x => (x,∫ w, F x w ∂μ)) =
      ∫ w, (xs.map (fun x => dot (F x w) x)).sum ∂μ := by
  induction xs with
  | nil => simp [totalWork]
  | cons x l ih =>
    obtain ⟨hint,he⟩ := ih (fun y hy => hi y (List.mem_cons_of_mem _ hy))
    have hx := hi x List.mem_cons_self
    have hd : Integrable (fun w => dot (F x w) x) μ := by
      simpa only [dot_comm (F x _),dot_eq_re] using (hx.const_mul (star x)).re
    simp only [List.map_cons,List.sum_cons]
    refine ⟨hd.add hint,?_⟩
    rw [integral_add hd hint,← he]
    change dot (∫ w, F x w ∂μ) x + _ = _
    rw [dot_comm,dot_integral_right _ _ hx]
    exact congrArg (· + _) (integral_congr_ae
      (Filter.Eventually.of_forall fun w => dot_comm x (F x w)))

/-- Work from one joint source measure with actual support shares. -/
theorem Forest.profile_identity (T : Forest) {xs : List ℂ} (e : (nodes xs).Nonempty)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn (nodes xs) (T.ray w) x) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    let pairs := xs.map fun x => (x,∫ w, T.load a x w ∂ν)
    totalForce pairs = 0 ∧ totalWork pairs = ∫ r, T.phi (nodes xs) r ∂μ := by
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  have law : ν.map (fun w => (w.1,w.2)) = μ.prod Measure.count := Measure.map_id
  have cont : ∀ i, Continuous (fun q => T.source q i) := by
    intro i; fin_cases i <;> simp [source] <;> fun_prop
  have k := compact_nodes xs
  have h := support_cont k e
  constructor
  · simp only [totalForce,List.map_map,Function.comp_def]
    change G ν (T.load a) xs = 0
    rw [g_integral ν _ _ hi]
    have eq : ∀ᵐ w ∂ν, (xs.map (fun z => T.load a z w)).sum = T.ray w := by
      filter_upwards [hs] with w hw
      have sum (l : List ℂ) : (l.map (fun z => T.load a z w)).sum = (l.map (a w)).sum • T.ray w := by
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,add_smul]; rfl
      rw [sum,hw.1,one_smul]
    rw [integral_congr_ae eq]
    exact (source_law ν μ hu Prod.fst Prod.snd measurable_id law T.source cont).trans
      (by simp [T.sum_source])
  · have eq : ∀ᵐ w ∂ν, (xs.map (fun x => dot (T.load a x w) x)).sum =
        support (nodes xs) (T.ray w) := by
      filter_upwards [hs] with w hw
      have sum (l : List ℂ) (sub : l ⊆ xs) :
          (l.map (fun x => dot (T.load a x w) x)).sum =
          (l.map (a w)).sum * support (nodes xs) (T.ray w) := by
        induction l with
        | nil => simp
        | cons x l ih =>
          have hx : x ∈ xs := sub List.mem_cons_self
          simp only [List.map_cons,List.sum_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),add_mul]
          by_cases zero : a w x = 0
          · simp [load,zero,dot]
          have eq := (dot_le_support k (show x ∈ nodes xs from hx) (T.ray w)).antisymm
            (support_le e (hw.2 x hx zero))
          rw [load,smul_dot,eq]
      rw [sum xs (by exact fun _ h => h),hw.1,one_mul]
    rw [(list_work_integral ν _ xs hi).2,integral_congr_ae eq]
    have law' := source_law ν μ hu Prod.fst Prod.snd measurable_id law
      (fun r i => support (nodes xs) (T.source r i)) (fun i => h.comp (cont i))
    simp_rw [T.sum_support] at law'
    unfold ray
    exact law'

theorem Forest.profile_work (T : Forest) {xs : List ℂ} (e : (nodes xs).Nonempty)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn (nodes xs) (T.ray w) x) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    let pairs := xs.map fun x => (x,∫ w, T.load a x w ∂ν)
    totalForce pairs = 0 ∧ μ.real univ * T.m (nodes xs) ≤ totalWork pairs := by
  obtain ⟨bal,eq⟩ := T.profile_identity e μ hu a hi hs
  have cont : ∀ i, Continuous (fun q => T.source q i) := by
    intro i; fin_cases i <;> simp [source] <;> fun_prop
  have k := compact_nodes xs
  have h := support_cont k e
  refine ⟨bal,?_⟩
  dsimp only at eq ⊢
  rw [eq]
  have ip : Integrable (T.phi (nodes xs)) μ := by
    have hc : Continuous (T.phi (nodes xs)) :=
      ((h.comp (continuous_id.mul continuous_const)).add
        (h.comp (continuous_id.mul continuous_const))).add (h.comp (continuous_id.mul continuous_const))
    obtain ⟨C,hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
    apply Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
    filter_upwards [hu] with r hr
    exact hC r (by simpa using hr)
  simpa only [integral_const,smul_eq_mul] using integral_mono_ae
    (integrable_const (T.m (nodes xs))) ip (hu.mono ((T.le_m k e _).mp le_rfl))

end Bellman.General
