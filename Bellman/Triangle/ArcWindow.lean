import Bellman.Triangle.CutApprox
import Bellman.Triangle.AngularGrid

open Set MeasureTheory Bellman.SO2 Bellman.Certification
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General

/-- Center n, half-width h. Work in a chart relative to the center,
so an arc may cross the seam of the principal chart. -/
def angleDistance (n z : ℂ) : ℝ := |(conj n * z).arg|

theorem arc_sign {n : ℂ} (hn : ‖n‖ = 1) {h : ℝ} (hh : h ∈ Icc 0 Real.pi) :
    let f := fun z => dot n z - Real.cos h
    Continuous f ∧ ∀ z : ℂ, ‖z‖ = 1 →
      (0 < f z ↔ angleDistance n z < h) ∧
      (0 ≤ f z ↔ angleDistance n z ≤ h) ∧
      (f z = 0 → z = n * cis (-h) ∨ z = n * cis h) := by
  refine ⟨(continuous_dot n).sub continuous_const,?_⟩
  intro z hz
  let a := (conj n * z).arg
  have ha : |a| ∈ Icc (0:ℝ) Real.pi := ⟨abs_nonneg _,abs_le.mpr
    ⟨(Complex.arg_mem_Ioc _).1.le,(Complex.arg_mem_Ioc _).2⟩⟩
  have unit : ‖conj n * z‖ = 1 := by simp [norm_mul,hn,hz]
  have rep : n * cis a = z := by
    rw [show cis a = conj n * z from angle_of_unit unit,← mul_assoc,unit_mul_conj hn,one_mul]
  have e : dot n z = Real.cos |a| := by
    rw [dot_eq_re,Real.cos_abs,← cis_re]
    exact congrArg Complex.re (angle_of_unit unit).symm
  change (0 < dot n z - Real.cos h ↔ |a| < h) ∧
    (0 ≤ dot n z - Real.cos h ↔ |a| ≤ h) ∧
    (dot n z - Real.cos h = 0 → _)
  rw [e,sub_pos,sub_nonneg,sub_eq_zero]
  refine ⟨Real.strictAntiOn_cos.lt_iff_lt hh ha,Real.strictAntiOn_cos.le_iff_le hh ha,?_⟩
  intro he
  have eq := Real.strictAntiOn_cos.injOn ha hh he
  rcases le_total 0 a with pos|neg
  · rw [abs_of_nonneg pos] at eq
    exact Or.inr (by rw [← eq,rep])
  · rw [abs_of_nonpos neg] at eq
    exact Or.inl (by rw [← eq,neg_neg,rep])

/-- Uniform bound for all oriented circular windows, including h=0 and
h=π. Each endpoint can be included or excluded independently. The same
threshold and protected set handle all three source multipliers w. -/
theorem moving_arc_windows {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hu : ∀ᵐ z ∂μ, ‖z‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ atoms μ ∧ ∃ d > 0,
      ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ g : ℂ → ℂ, Measurable g → EqOn g id (↑F : Set ℂ) →
        (∀ q, ‖q‖ = 1 → ‖g q‖ = 1 ∧ ‖q-g q‖ < δ) →
      ∀ n : ℂ, ‖n‖ = 1 → ∀ h ∈ Icc (0:ℝ) Real.pi,
      ∀ A : Set ℂ, MeasurableSet A →
        (∀ z, ‖z‖ = 1 → (angleDistance n z < h → z ∈ A) ∧
          (z ∈ A → angleDistance n z ≤ h)) →
      ∀ w : ℂ, ‖(∫ z in A, z*w ∂μ) - ∫ z in A, z*w ∂(μ.map g)‖ ≤
        2*‖w‖*ε + ‖w‖*μ.real univ*δ := by
  obtain ⟨F,hF,d,hd,err⟩ := moving_circle_cuts hu he
  refine ⟨F,hF,d,hd,?_⟩
  intro δ hδ hδd g hg fix near n hn h hh A hA side w
  rw [setIntegral_map hA (show AEStronglyMeasurable (fun z : ℂ => z*w) (μ.map g)
    from (measurable_id.mul measurable_const).aestronglyMeasurable) hg.aemeasurable]
  obtain ⟨c,s⟩ := arc_sign hn hh
  apply err δ hδ hδd g hg fix near (n*cis (-h)) (n*cis h)
    (by simp [norm_mul,hn]) (by simp [norm_mul,hn]) _ c
    (fun z hz => (s z hz).2.2) A hA _ w
  intro z hz
  exact ⟨fun k => (side z hz).1 ((s z hz).1.mp k),
    fun k => (s z hz).2.1.mpr ((side z hz).2 k)⟩

/-- Rotating a source window back to the common q circle preserves the
relative angle exactly, including the principal-chart seam. -/
theorem angleDistance_rotate (n r z : ℂ) :
    angleDistance n (z*r) = angleDistance (conj r*n) z := by
  simp only [angleDistance,map_mul,starRingEnd_self_apply]
  congr 2
  ring

namespace Forest

theorem AngularMesh.contacts {T : Forest} {S : Set ℂ} {f : ℂ → ℂ} {δ : ℝ}
    (m : T.AngularMesh S f δ) {q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (eq : f q = f r) (j : Fin 3) {x : ℂ} (hx : x ∈ S) :
    dot (T.source q j) x = support S (T.source q j) ↔
    dot (T.source r j) x = support S (T.source r j) := by
  obtain ⟨_,_,_,a,b⟩ := m.2.2 q hq
  obtain ⟨_,_,_,c,d⟩ := m.2.2 r hr
  rw [eq] at a b
  exact ⟨fun h => d j x hx (a j x hx h),fun h => b j x hx (c j x hx h)⟩

/-- A non-singleton window contains no simultaneous contact event.
Every source therefore has a unique fixed support point throughout it. -/
theorem AngularMesh.unique_support {T : Forest} {S : Set ℂ} {f : ℂ → ℂ} {δ : ℝ}
    (m : T.AngularMesh S f δ) (hs : S.Finite) (he : S.Nonempty)
    {q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (ne : q ≠ r)
    (eq : f q = f r) (j : Fin 3) :
    ∃! x, x ∈ S ∧ dot (T.source q j) x = support S (T.source q j) := by
  obtain ⟨E,_,sub,key⟩ := m.1
  have outside : q ∉ T.schedule S := by
    intro h
    have a := ((key q r hq hr).mp eq).cut (sub ⟨q,h,rfl⟩)
    exact ne ((angle_of_unit hq).symm.trans ((congrArg cis a).trans (angle_of_unit hr)))
  have no : ¬ Tie S (T.source q j) := by
    intro b
    apply outside
    obtain ⟨h₁,_,_,h₂,h₃,_⟩ := T.projections
    have pos := T.pos
    fin_cases j
    · exact Or.inl (Or.inl (tie_mem hq (by
        intro z; rw [z,dot_comm,dot_zero,dot_comm,dot_zero] at h₁; linarith) b))
    · exact Or.inl (Or.inr (tie_mem hq (by
        intro z; rw [z,dot_comm,dot_zero,dot_comm,dot_zero] at h₂; linarith) b))
    · exact Or.inr (tie_mem hq (by
        intro z; rw [z,dot_comm,dot_zero,dot_comm,dot_zero] at h₃; linarith) b)
  obtain ⟨x,hx,h⟩ := support_attained hs.isCompact he (T.source q j)
  exact ⟨x,⟨hx,h⟩,fun y hy => by
    by_contra ne'
    exact no ⟨y,hy.1,x,hx,ne',hy.2,h⟩⟩

end Forest
end Bellman.General
