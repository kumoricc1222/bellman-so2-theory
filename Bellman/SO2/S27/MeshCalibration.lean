import Bellman.SO2.S27.GateBounds
import Bellman.SO2.S28.ForceWork

namespace Bellman.SO2.S27
open Set Filter
open scoped Topology

abbrev ArcSource (k : ℕ) := Fin 2 × Fin (k+1) × Fin 3
abbrev MeshSource (k : ℕ) := AtomicSource ⊕ ArcSource k

noncomputable def cornerMass (z l : ℝ) : ℝ := 2*Real.sin (delta z l)

noncomputable def baseMass (z l q : ℝ) : ℝ :=
  (2*legB z*Real.cos l-legB z*Real.cos q-3*legA z*Real.sin q)/legA z

noncomputable def meshAtomWeights (l1 l2 ν : ℝ) (i : Fin 10) : ℝ :=
  (![l1,l2,ν,ν,0,0,0,0,0,0] : Fin 10 → ℝ) i

private theorem meshAtomWeights_total (l1 l2 ν : ℝ) :
    ∑ f, meshAtomWeights l1 l2 ν f = l1+l2+2*ν := by
  simp only [meshAtomWeights,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.head_cons,Matrix.tail_cons,add_zero]
  ring

noncomputable def meshNormal (p q : ℝ) (n : ℂ) {k : ℕ} (σ : Fin 2) (i : Fin (k+1)) : ℂ :=
  (if σ = 0 then 1 else -1)*cis (meshMidpoint p q k i.val)*n

@[simp] theorem norm_meshNormal (p q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) {k : ℕ}
    (σ : Fin 2) (i : Fin (k+1)) : ‖meshNormal p q n σ i‖ = 1 := by
  unfold meshNormal
  split <;> simp [norm_mul,hn]

noncomputable def mixedLoad (z l p q : ℝ) (n : ℂ) (l1 l2 ν split : ℝ) (k : ℕ) :
    MeshSource k → ℂ
  | .inl a => sourceForce z l q n (meshAtomWeights l1 l2 ν) split a
  | .inr (σ,i,j) => meshWeight p q k • forestVector z (meshNormal p q n σ i) j

theorem mixedLoad_balance {z : ℝ} (hz : z ∈ Icc 0 1) (l p q : ℝ) (n : ℂ)
    (l1 l2 ν split : ℝ) (k : ℕ) : ∑ i, mixedLoad z l p q n l1 l2 ν split k i = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ i, sourceForce z l q n (meshAtomWeights l1 l2 ν) split i) +
    ∑ i : ArcSource k, meshWeight p q k • forestVector z (meshNormal p q n i.1 i.2.1) i.2.2 = 0
  rw [finite_force_balance hz,zero_add,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,← Finset.smul_sum,forestVector_balance hz]
  simp

private theorem mesh_forest_work {z : ℝ} {K : Set ℂ} {n : ℂ} {pt : Fin 3 → ℂ}
    (h : ∀ j, dot (forestDirection z n j) (pt j) = support K (forestDirection z n j)) (w : ℝ) :
    (∑ j, dot (w • forestVector z n j) (pt j)) = w*supportCost (legA z) (legB z) K n := by
  let X := firstNormal (legA z) (legB z)*n
  let E := secondNormal (legA z) (legB z)*n
  have h0 : dot n (pt 0) = support K n := h 0
  have h1 : dot X (pt 1) = support K X := h 1
  have h2 : dot E (pt 2) = support K E := h 2
  rw [Fin.sum_univ_three]
  change dot (w • n) (pt 0) + dot (w • (legB z • X)) (pt 1) +
    dot (w • (legA z • E)) (pt 2) = w*(legB z*support K X+legA z*support K E+support K n)
  simp only [smul_dot,h0,h1,h2]
  ring

/-- The mixed corner-and-arc certificate has the claimed support work at
every mesh size, provided the actual force cuts satisfy the unit bound. -/
theorem mixedLoad_work_le {z l p q l1 l2 ν m split : ℝ} (hz : z ∈ Icc 0 1)
    (hpq : p ≤ q) (hwidth : q-p ≤ Real.pi/2) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hν : 0 ≤ ν)
    {n : ℂ} (k : ℕ) (x : ℕ → ℂ) (visit : MeshSource k → ℕ) (N : ℕ) {K : Set ℂ}
    (hvisit : ∀ j, visit j ≤ N) (pt : Fin 25 → ℂ) (hatom : AtomicContacts z l q n K pt)
    (hpt : ∀ i, x (visit (.inl i)) = pt (sourceLabel i))
    (harc : ∀ (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3),
      let v := forestDirection z (meshNormal p q n σ i) j
      dot v (x (visit (.inr (σ,i,j)))) = support K v)
    (hfloor : ∀ f, m ≤ supportCost (legA z) (legB z) K (forestNormal z l q n f))
    (hfloorArc : ∀ σ (i : Fin (k+1)), m ≤ supportCost (legA z) (legB z) K (meshNormal p q n σ i))
    (hprefix : ∀ j < N, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j),
      mixedLoad z l p q n l1 l2 ν split k i‖ ≤ 1) :
    (l1+l2+2*ν+2*((k : ℝ)+1)*meshWeight p q k)*m ≤
      ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  have hw := meshWeight_nonneg hpq hwidth k
  have ha (f : Fin 10) : 0 ≤ meshAtomWeights l1 l2 ν f := by
    fin_cases f <;> simp [meshAtomWeights, hl1, hl2, hν]
  have hfinite := finite_sources_work_le x visit _ N 1 hvisit
    (mixedLoad_balance hz l p q n l1 l2 ν split k) hprefix
  rw [one_mul,Fintype.sum_sum_type] at hfinite
  simp only [mixedLoad,hpt,finite_force_work hatom] at hfinite
  rw [Fintype.sum_prod_type] at hfinite
  simp_rw [Fintype.sum_prod_type,mesh_forest_work (harc _ _) (meshWeight p q k)] at hfinite
  have hatomSum := Finset.sum_le_sum (s := Finset.univ) (fun f _ =>
    mul_le_mul_of_nonneg_left (hfloor f) (ha f))
  rw [← Finset.sum_mul,meshAtomWeights_total] at hatomSum
  have harcSum : (∑ _ : Fin 2, ∑ _ : Fin (k+1), meshWeight p q k*m) ≤ _ :=
    Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hfloorArc σ i) hw
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at harcSum
  norm_num only [Nat.cast_zero,zero_add,one_add_one_eq_two] at harcSum
  calc
    _ = (l1+l2+2*ν)*m + 2*(((k : ℝ)+1)*(meshWeight p q k*m)) := by ring
    _ ≤ _ := (add_le_add hatomSum harcSum).trans hfinite

theorem candidateMass_decompose (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    candidateMass z = baseMass z l q + 2*cornerMass z l + 2*(q-entryAngle z l) := by
  dsimp [candidateMass,baseMass,cornerMass]
  ring


/-- After the mixed unit-force bounds are proved for sufficiently fine
meshes, the exact arc masses follow by the chord-mass limit. -/
theorem lower_of_mixed_mesh (z : Icc (1/4 : ℝ) S28.e27)
    (hparam : (z : ℝ) ∈ Icc 0 1) {n : ℂ} (hn : ‖n‖ = 1)
    {K : Set ℂ} (x : ℕ → ℂ) (N : ℕ) {m : ℝ}
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) K n)
    (pt : Fin 25 → ℂ)
    (hatom : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K pt)
    (hpq : entryAngle z (branchAngles z).1 < (branchAngles z).2)
    (hwidth : (branchAngles z).2-entryAngle z (branchAngles z).1 ≤ Real.pi/2)
    (hν : 0 ≤ cornerMass z (branchAngles z).1)
    (k₀ : ℕ)
    (hs : ∀ k ≥ k₀, ∃ (visit : MeshSource k → ℕ) (l1 l2 split : ℝ),
      let l := (branchAngles z).1
      let p := entryAngle z l
      let q := (branchAngles z).2
      0 ≤ l1 ∧ 0 ≤ l2 ∧ l1+l2 = baseMass z l q ∧
      (∀ i, visit i ≤ N) ∧ (∀ i, x (visit (.inl i)) = pt (sourceLabel i)) ∧
      (∀ (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3),
        let v := forestDirection z (meshNormal p q n σ i) j
        dot v (x (visit (.inr (σ,i,j)))) = support K v) ∧
      (∀ j < N, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j),
        mixedLoad z l p q n l1 l2 (cornerMass z l) split k i‖ ≤ 1)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  let l := (branchAngles z).1
  let p := entryAngle z l
  let q := (branchAngles z).2
  let M := baseMass z l q + 2*cornerMass z l
  have hbound : ∀ᶠ k : ℕ in atTop,
      (M+2*(((k : ℝ)+1)*meshWeight p q k))*m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨visit,l1,l2,split,h1,h2,hB,hvisit,hpt,harc,hprefix⟩ := hs k hk
    have hh := mixedLoad_work_le hparam hpq.le hwidth h1 h2 hν k x visit N hvisit pt hatom hpt harc
      (fun f => hfloor _ (by rw [forestNormal,norm_mul,norm_cis,hn,mul_one]))
      (fun σ i => hfloor _ (norm_meshNormal _ _ hn σ i)) hprefix
    simpa only [hB,M,mul_assoc] using hh
  have hlim := (((mesh_mass_tendsto hpq).const_mul 2).const_add M).mul_const m
  rw [candidateMass_decompose]
  exact le_of_tendsto hlim hbound

end Bellman.SO2.S27
