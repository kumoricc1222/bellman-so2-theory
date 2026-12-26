import Bellman.SO2.S27.Candidate
import Bellman.SO2.FiniteSources

/-! Balance and support work for the ten forests of the S27 finite certificates.
The 25 positions use the saved order TadpoWfvqJjkMgertUbysHihF. -/
namespace Bellman.SO2.S27
open Set

/-- Forest rows are 0, π, the corner pair, the q pair, the p pair, and the
orthogonal pair. Columns are the hypotenuse, X, and E. -/
def labelOf (f : Fin 10) (i : Fin 3) : Fin 25 :=
  (![![0,8,15],![12,20,3],![21,5,12],![9,17,0],![23,7,14],![11,19,2],
    ![22,6,13],![10,18,1],![4,12,17],![16,0,5]] : Fin 10 → Fin 3 → Fin 25) f i

noncomputable def forestAngle (z l q : ℝ) (f : Fin 10) : ℝ :=
  (![0,Real.pi,-Real.arcsin (legB z),Real.pi-Real.arcsin (legB z),q,q+Real.pi,
    entryAngle z l,entryAngle z l+Real.pi,Real.pi/2-Real.arcsin (legB z),
    Real.pi+Real.pi/2-Real.arcsin (legB z)] : Fin 10 → ℝ) f

noncomputable def forestVector (z : ℝ) (v : ℂ) (i : Fin 3) : ℂ :=
  (![v,legB z • (firstNormal (legA z) (legB z)*v),
    legA z • (secondNormal (legA z) (legB z)*v)] : Fin 3 → ℂ) i

noncomputable def forestDirection (z : ℝ) (v : ℂ) (i : Fin 3) : ℂ :=
  (![v,firstNormal (legA z) (legB z)*v,secondNormal (legA z) (legB z)*v] : Fin 3 → ℂ) i

noncomputable def forestNormal (z l q : ℝ) (n : ℂ) (f : Fin 10) : ℂ :=
  cis (forestAngle z l q f)*n

theorem forestVector_balance {z : ℝ} (hz : z ∈ Icc 0 1) (v : ℂ) :
    ∑ i, forestVector z v i = 0 := by
  have h := normals_balance (legA z) (legB z) v
  rw [legs_sq hz.1 hz.2,sub_self,zero_smul] at h
  rw [Fin.sum_univ_three]
  change v + legB z • (firstNormal (legA z) (legB z)*v) +
    legA z • (secondNormal (legA z) (legB z)*v) = 0
  linear_combination h

/-- The last two sources split a single hypotenuse load between F and T. -/
abbrev AtomicSource := (Fin 10 × Fin 3) ⊕ Fin 2

def sourceLabel : AtomicSource → Fin 25
  | .inl (f,i) => labelOf f i
  | .inr j => (![24,0] : Fin 2 → Fin 25) j

noncomputable def sourceForce (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ) :
    AtomicSource → ℂ
  | .inl (f,i) => w f • forestVector z (forestNormal z l q n f) i
  | .inr j => (![split • n,-(split • n)] : Fin 2 → ℂ) j

theorem finite_force_balance {z : ℝ} (hz : z ∈ Icc 0 1) (l q : ℝ) (n : ℂ)
    (w : Fin 10 → ℝ) (split : ℝ) :
    ∑ i, sourceForce z l q n w split i = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  change (∑ f, ∑ i : Fin 3, w f • forestVector z (forestNormal z l q n f) i) +
    (split • n + -(split • n)) = 0
  simp only [← Finset.smul_sum,forestVector_balance hz,smul_zero,Finset.sum_const_zero,
    add_neg_cancel,add_zero]

def AtomicContacts (z l q : ℝ) (n : ℂ) (K : Set ℂ) (pt : Fin 25 → ℂ) : Prop :=
  (∀ f i, dot (forestDirection z (forestNormal z l q n f) i) (pt (labelOf f i)) =
    support K (forestDirection z (forestNormal z l q n f) i)) ∧
  dot n (pt 24) = dot n (pt 0)

theorem finite_force_work {z l q : ℝ} {n : ℂ} {K : Set ℂ} {pt : Fin 25 → ℂ}
    (h : AtomicContacts z l q n K pt) (w : Fin 10 → ℝ) (split : ℝ) :
    (∑ i, dot (sourceForce z l q n w split i) (pt (sourceLabel i))) =
      ∑ f, w f*supportCost (legA z) (legB z) K (forestNormal z l q n f) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  change (∑ f, ∑ i : Fin 3, dot (w f • forestVector z (forestNormal z l q n f) i)
    (pt (labelOf f i))) + (dot (split • n) (pt 24)+dot (-(split • n)) (pt 0)) = _
  rw [dot_comm (split • n),dot_comm (-(split • n)),dot_neg,dot_smul,dot_smul,
    dot_comm (pt 24),dot_comm (pt 0),h.2,add_neg_cancel,add_zero]
  apply Finset.sum_congr rfl
  intro f _
  let v := forestNormal z l q n f
  let X := firstNormal (legA z) (legB z)*v
  let E := secondNormal (legA z) (legB z)*v
  have e0 : dot v (pt (labelOf f 0)) = support K v := h.1 f 0
  have e1 : dot X (pt (labelOf f 1)) = support K X := h.1 f 1
  have e2 : dot E (pt (labelOf f 2)) = support K E := h.1 f 2
  rw [Fin.sum_univ_three]
  change dot (w f • v) (pt (labelOf f 0)) + dot (w f • (legB z • X)) (pt (labelOf f 1)) +
    dot (w f • (legA z • E)) (pt (labelOf f 2)) =
    w f*(legB z*support K X+legA z*support K E+support K v)
  simp only [smul_dot,e0,e1,e2]
  ring

theorem finite_mass_le_traversal {z l q : ℝ} (hz : z ∈ Icc 0 1) {n : ℂ}
    {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) (m : ℝ)
    (h : AtomicContacts z l q n K (fun i => x (visit i)))
    (w : Fin 10 → ℝ) (hw : ∀ f, 0 ≤ w f) (split : ℝ)
    (hvisit : ∀ i, visit i ≤ k)
    (hm : ∀ f, m ≤ supportCost (legA z) (legB z) K (forestNormal z l q n f))
    (hn : ∀ j < k, ‖∑ i ∈ Finset.univ.filter (fun i => visit (sourceLabel i) ≤ j),
      sourceForce z l q n w split i‖ ≤ 1) :
    (∑ f, w f)*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ := by
  have hwork := finite_sources_work_le x (visit ∘ sourceLabel) (sourceForce z l q n w split) k 1
    (fun i => hvisit (sourceLabel i)) (finite_force_balance hz l q n w split) hn
  simp only [Function.comp_apply,one_mul] at hwork
  rw [finite_force_work h w split] at hwork
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hm f) (hw f)).trans hwork

noncomputable def forceAtLabel (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ) (j : Fin 25) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : AtomicSource => sourceLabel i = j),
    sourceForce z l q n w split i

theorem forceAtLabel_cut (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ)
    (s : Finset (Fin 25)) :
    (∑ j ∈ s, forceAtLabel z l q n w split j) =
      ∑ i ∈ Finset.univ.filter (fun i => sourceLabel i ∈ s), sourceForce z l q n w split i := by
  simp only [forceAtLabel,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : sourceLabel i ∈ s
  · rw [if_pos hi,Finset.sum_eq_single (sourceLabel i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [hi]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : sourceLabel i ≠ j := fun he => hi (he ▸ hj)
    simp [hne]

end Bellman.SO2.S27
