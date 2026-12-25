import Bellman.Triangle.Directed

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

def columnCode (word : ℂ → List ℕ) (l : List ℂ) : ℤ :=
  ((l.flatMap word).map fun i => (2:ℤ)^i).sum

def maskKey (k : ℕ) (m : ℤ) := min m (2^k - 1 - m)

theorem maskKey_complement (k : ℕ) (m : ℤ) :
    maskKey k (2^k - 1 - m) = maskKey k m := by
  unfold maskKey
  rw [sub_sub_cancel, min_comm]

theorem code_balance {b xs : List ℂ} (hb : b.Perm xs)
    (word : ℂ → List ℕ) {k : ℕ} (num : b.flatMap word = List.range k) (m : ℕ) :
    columnCode word (xs.take m) + columnCode word (xs.drop m) = 2^k-1 := by
  have eq : columnCode word xs = columnCode word b :=
    ((hb.symm.flatMap_right word).map _).sum_eq
  have code (n : ℕ) : ((List.range n).map fun i => (2:ℤ)^i).sum = 2^n-1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,pow_succ]; simp; ring
  have add (l r) : columnCode word (l++r) = columnCode word l + columnCode word r := by
    simp only [columnCode,List.flatMap_append,List.map_append,List.sum_append]
  rw [← add,List.take_append_drop,eq,columnCode,num,code]

theorem TraceBlock.prefix_key {b p q xs s d : List ℂ} {m : ℕ}
    (tr : TraceBlock b p q (xs.drop m)) (hb : b.Perm xs) (hp : b = p ++ s) (hq : b = q ++ d)
    (word : ℂ → List ℕ) {k : ℕ} (num : b.flatMap word = List.range k) :
    let i := (p.flatMap word).length
    let j := (q.flatMap word).length
    maskKey k (columnCode word (xs.take m)) =
      maskKey k ((2:ℤ)^(max i j) - 2^(min i j)) := by
  intro i j
  have bal := code_balance hb word num m
  have comp : columnCode word (xs.take m) = 2^k-1-columnCode word (xs.drop m) := by omega
  rw [comp,maskKey_complement]
  have cases := tr.fixed_mask hp hq word num
  change (i ≤ j ∧ columnCode word (xs.drop m) = 2^j-2^i) ∨
    (j ≤ i ∧ columnCode word (xs.drop m) = (2^k-1)-(2^i-2^j)) ∨
    (i=0 ∧ j=k ∧ columnCode word (xs.drop m)=0) at cases
  rcases cases with ⟨h,e⟩|⟨h,e⟩|⟨h,h',e⟩
  · rw [e,max_eq_right h,min_eq_left h]
  · rw [e,max_eq_left h,min_eq_right h,maskKey_complement]
  · rw [h,h',e,max_eq_right (Nat.zero_le k),min_eq_left (Nat.zero_le k),pow_zero]
    simpa only [sub_zero] using (maskKey_complement k 0).symm

/-- The boundary and the angular profile are fixed before the numbering,
the envelopes and the prefix. The only numeric tests use the prefix key.
At equal ranks the endpoints of the tested chord are still independent. -/
theorem Forest.fixed_envelope (T : Forest) {xs : List ℂ} (hne : xs ≠ [])
    (short : shortest xs) (c : ℝ) (hc : ∀ x ∈ xs, ¬ StrictSupportOn (nodes xs) (cis c) x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn (nodes xs) (T.ray w) x) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    let P := profile ν c (liftAngle c ∘ T.ray) T.ray (T.load a)
    ∃ b : List ℂ, b.Perm xs ∧ OrientedBoundary b ∧
    (∃ angle : ℂ → ℝ, b.Pairwise (fun x y => angle x < angle y) ∧
      ∀ x ∈ xs, angle x ∈ Ioo c (c+2*Real.pi) ∧
        StrictSupportOn {z | z ∈ xs} (cis (angle x)) x) ∧
    ∀ (word : ℂ → List ℕ) (k : ℕ), b.flatMap word = List.range k →
    ∀ (box : ℕ → Set ℂ),
      (∀ p s u, b = p ++ s → u ∈ Icc c (c+2*Real.pi) → Located (nodes xs) c p s u →
        P p u ∈ box (p.flatMap word).length) →
      (∀ m, 0 < m → m < xs.length → ∀ i j : ℕ, i ≤ j → j ≤ k →
        maskKey k (columnCode word (xs.take m)) = maskKey k (2^j-2^i) →
        ∀ x ∈ box i, ∀ y ∈ box j, ‖y-x‖ ≤ 1) →
      ∀ m, 0 < m → m < xs.length → ‖G ν (T.load a) (xs.drop m)‖ ≤ 1 := by
  intro ν P
  obtain ⟨nd,he,hmin⟩ := short
  obtain ⟨b,hb,ho,order,all⟩ := T.source_chord_fixed hne nd (fun _ hz => he.subset hz)
    hmin c hc μ hu a hi hs
  refine ⟨b,hb,ho,order,?_⟩
  intro word k num box cover tests m hm hml
  obtain ⟨p,q,s,d,u,v,hp,hq,hu',hv,tr,lu,lv,eq⟩ := all m hm hml.le
  have key := tr.prefix_key hb hp hq word num
  have rank {l r : List ℂ} (eq : b = l ++ r) : (l.flatMap word).length ≤ k := by
    have e := congrArg List.length num
    rw [eq,List.flatMap_append,List.length_append,List.length_range] at e
    omega
  have x := cover p s u hp hu' lu
  have y := cover q d v hq hv lv
  change G ν (T.load a) (xs.drop m) = P q v - P p u at eq
  rw [eq]
  dsimp only at key
  rcases le_total (p.flatMap word).length (q.flatMap word).length with h|h
  · rw [max_eq_right h,min_eq_left h] at key
    exact tests m hm hml _ _ h (rank hq) key _ x _ y
  · rw [max_eq_left h,min_eq_right h] at key
    rw [norm_sub_rev]
    exact tests m hm hml _ _ h (rank hp) key _ y _ x

end Bellman.General
