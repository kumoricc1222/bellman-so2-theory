import Bellman.RightPilot.Arc25.RootCheck
import Mathlib.Topology.Compactness.Compact

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25

private theorem formula_val {W : Fin 4 → SlopeBox (Fin 3)} {a : Formula}
    {b : SlopeBox (Fin 3)} (hb : a.run W = some b)
    {x : Vec} {v : Fin 4 → ℝ} (hv : ∀ i, (W i).Encloses x x (v i) (v i)) :
    b.val.Contains (a.eval v) := by
  have h := Formula.sound (x := x) (y := x) hv hb
  exact h.1

/-- Successful interval evaluation guarantees continuity on the input box. -/
private theorem formula_continuous {α : Type*} [TopologicalSpace α]
    (W : Fin 4 → SlopeBox (Fin 3)) (v : α → Fin 4 → ℝ) (x : α → Vec)
    (hv : ∀ t i, (W i).Encloses (x t) (x t) (v t i) (v t i))
    (hvc : ∀ i, Continuous (fun t => v t i))
    (a : Formula) {b : SlopeBox (Fin 3)} (hb : a.run W = some b) :
    Continuous (fun t => a.eval (v t)) := by
  induction a generalizing b with
  | lit q => exact continuous_const
  | coord j => exact hvc j
  | add a c ia ic =>
    simp [Formula.run, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,C,hC,_⟩ := hb
    exact (ia hA).add (ic hC)
  | sub a c ia ic =>
    simp [Formula.run, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,C,hC,_⟩ := hb
    exact (ia hA).sub (ic hC)
  | mul a c ia ic =>
    simp [Formula.run, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,C,hC,_⟩ := hb
    exact (ia hA).mul (ic hC)
  | neg a ia =>
    simp [Formula.run, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,_⟩ := hb
    exact (ia hA).neg
  | inv a ia =>
    simp only [Formula.run, bind, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,h⟩ := hb
    split at h
    · rename_i hp
      have hn (t : α) : a.eval (v t) ≠ 0 := by
        have he := GridInterval.contains_iff.mp (formula_val hA (hv t))
        have hp' : (0:ℝ) < (A.val.lo : ℝ) / GridInterval.scale :=
          div_pos (by exact_mod_cast hp) GridInterval.grid_positive
        exact ne_of_gt (hp'.trans_le he.1)
      exact (ia hA).inv₀ hn
    · contradiction
  | sqrt a ia =>
    simp only [Formula.run, bind, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,h⟩ := hb
    exact Real.continuous_sqrt.comp (ia hA)
  | sin a ia =>
    simp only [Formula.run, bind, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,h⟩ := hb
    exact Real.continuous_sin.comp (ia hA)
  | cos a ia =>
    simp only [Formula.run, bind, Option.bind_eq_some_iff] at hb
    obtain ⟨A,hA,h⟩ := hb
    exact Real.continuous_cos.comp (ia hA)

/-- Continuity of a unique zero selected in a compact set. -/
theorem continuousOn_unique_zero {Z : Set ℝ} {K : Set Vec} (hk : IsCompact K)
    (F : ℝ → Vec → Vec) (f : ℝ → Vec)
    (hF : Continuous (fun p : Z × K => F p.1 p.2))
    (hf : ∀ z ∈ Z, f z ∈ K ∧ F z (f z) = 0)
    (hu : ∀ z ∈ Z, ∀ x ∈ K, F z x = 0 → x = f z) :
    ContinuousOn f Z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let g : Z → K := fun z => ⟨f z, (hf z z.2).1⟩
  have hg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    let T : Set (Z × K) := {p | F p.1 p.2 = 0 ∧ p.2 ∈ s}
    have hT : IsClosed T :=
      (isClosed_eq hF continuous_const).inter (hs.preimage continuous_snd)
    have he : g ⁻¹' s = Prod.fst '' T := by
      ext z
      constructor
      · intro hz
        exact ⟨(z,g z), ⟨(hf z z.2).2, hz⟩, rfl⟩
      · rintro ⟨⟨w,x⟩, ⟨hw,hx⟩, he⟩
        change w = z at he
        subst w
        have hx' : (x : Vec) = f z := hu z z.2 x x.2 hw
        have he' : x = g z := Subtype.ext hx'
        simpa only [he'] using hx
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hT
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp hg

/-- S25 branch continuity when the residual is continuous on the closed box. -/
theorem Cell.continuous_branch {c : Cell} (ha : c.admissible) (hu : c.UniqueRoot)
    (f : ℝ → Vec)
    (hf : ∀ z, c.Z.Contains z → c.Contains z (f z 0) (f z 1) (f z 2) ∧
      Root z (f z 0) (f z 1) (f z 2))
    (hF : Continuous (fun p : {z : ℝ // c.Z.Contains z} × c.domain =>
      system p.1 p.2)) : ContinuousOn f {z | c.Z.Contains z} := by
  have hk : IsCompact c.domain := by
    rw [show c.domain = ⋂ i, {x : Vec | |x i - c.center i| ≤ (c.radii i : ℝ)} from by
      ext x
      simp [Cell.domain, slab]]
    -- The domain is a closed bounded subset of a finite-dimensional space.
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_iInter fun i => isClosed_le
        ((continuous_apply i).sub continuous_const |>.abs) continuous_const
    · apply (Metric.isBounded_closedBall (x := c.center)
        (r := ∑ i, (c.radii i : ℝ))).subset
      intro x hx
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => by
        exact_mod_cast ha.1 i)).2
      intro i
      rw [Real.norm_eq_abs]
      have hi : |x i - c.center i| ≤ (c.radii i : ℝ) := by
        have : x ∈ c.domain := by
          change x ∈ slab _ _
          simpa only [Cell.domain, slab, mem_iInter, mem_setOf_eq] using hx
        exact this i
      exact hi.trans (Finset.single_le_sum (fun j _ => (show (0:ℝ) ≤ (c.radii j : ℝ) by
        exact_mod_cast (ha.1 j)))
        (Finset.mem_univ i))
  apply continuousOn_unique_zero hk system f hF
  · intro z hz
    obtain ⟨h,hr⟩ := hf z hz
    have hx := (Cell.domain_coords hz).mpr h
    obtain ⟨a,b⟩ := ha.range hz hx
    exact ⟨hx, (scalar_iff a b).mpr hr⟩
  · intro z hz x hx hzero
    obtain ⟨a,b⟩ := ha.range hz hx
    have hroot := (scalar_iff a b).mp hzero
    have hpair : c.Contains z (x 0) (x 1) (x 2) ∧ Root z (x 0) (x 1) (x 2) :=
      ⟨(Cell.domain_coords hz).mp hx, hroot⟩
    exact (hu z hz).unique hpair (hf z hz)

theorem Cell.continuous_branch_of_runXYZ {c : Cell} (ha : c.admissible)
    (hu : c.UniqueRoot) {T : Fin 3 → SlopeBox (Fin 3)}
    (ht : ∀ i, runXYZ c.Z c.sides i = some (T i))
    (f : ℝ → Vec)
    (hf : ∀ z, c.Z.Contains z → c.Contains z (f z 0) (f z 1) (f z 2) ∧
      Root z (f z 0) (f z 1) (f z 2)) : ContinuousOn f {z | c.Z.Contains z} := by
  apply Cell.continuous_branch ha hu f hf
  let W : Fin 4 → SlopeBox (Fin 3) := ![SlopeBox.const c.Z,
    SlopeBox.var 0 (c.sides 0), SlopeBox.var 1 (c.sides 1), SlopeBox.var 2 (c.sides 2)]
  let X := {z : ℝ // c.Z.Contains z} × c.domain
  let v : X → Fin 4 → ℝ := fun p => ![(p.1 : ℝ), p.2.val 0, p.2.val 1, p.2.val 2]
  have hv (p : X) (i : Fin 4) : (W i).Encloses p.2.val p.2.val (v p i) (v p i) := by
    have hp := Cell.domain_iff.mp p.2.property
    fin_cases i
    · exact SlopeBox.const_sound _ p.1.property
    · exact SlopeBox.var_sound 0 _ (hp 0) (hp 0)
    · exact SlopeBox.var_sound 1 _ (hp 1) (hp 1)
    · exact SlopeBox.var_sound 2 _ (hp 2) (hp 2)
  have hvc (i : Fin 4) : Continuous (fun p : X => v p i) := by
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)
  apply continuous_pi
  intro i
  have hi := formula_continuous W v (fun p => p.2.val) hv hvc (residual i) (ht i)
  simpa only [v, residual_eval, system] using hi

end Bellman.RightPilot.Arc25
