import Bellman.SO2.ArcMesh
import Bellman.SO2.FiniteSources
import Bellman.SO2.S28.AForceIdentity
import Bellman.SO2.S28.ContactGeometry

/-! Balanced atomic and arc loads provide a finite-chain lower bound.
Each angular cell uses its exact chord mass and a support point at its
midpoint. Force bounds are imposed on actual visits, including ties. -/

open Set

namespace Bellman.SO2.S28

open S29 (Mark)
open S29.Mark

def atomMark : Fin 7 → Mark := ![F,M,T,p,q,r,s]

noncomputable def atomLoad (z : ℝ) (n : ℂ) (l1 l2 c : ℝ) : Fin 7 → ℂ :=
  ![c • n, l2 • (-n), (l1-c) • n,
    l2 • (-(S29.firstBasis z n)), l1 • S29.secondBasis z n,
    l1 • S29.firstBasis z n, l2 • (-(S29.secondBasis z n))]

noncomputable def arcDirection (z : ℝ) (n : ℂ) : Fin 3 → ℂ :=
  ![n, firstNormal (legA z) (legB z)*n, secondNormal (legA z) (legB z)*n]

noncomputable def arcWeight (z : ℝ) : Fin 3 → ℝ := ![1,legB z,legA z]

noncomputable def arcNormal (z p q : ℝ) (n : ℂ) {k : ℕ} (σ : Fin 2) (i : Fin (k+1))
    (j : Fin 3) : ℂ :=
  arcDirection z ((if σ = 0 then 1 else -1)*cis (meshMidpoint p q k i.val)*n) j

abbrev ForceSource (k : ℕ) := Fin 7 ⊕ (Fin 2 × Fin (k+1) × Fin 3)

noncomputable def meshLoad (z p q : ℝ) (n : ℂ) (l1 l2 c : ℝ) (k : ℕ) :
    ForceSource k → ℂ
  | .inl j => atomLoad z n l1 l2 c j
  | .inr (σ,i,j) => (meshWeight p q k*arcWeight z j) • arcNormal z p q n σ i j

private theorem atom_load_balance {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (n : ℂ) (l1 l2 c : ℝ) : ∑ i, atomLoad z n l1 l2 c i = 0 := by
  have hh := S29.basis_balance z hz0 hz1 n
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, atomLoad, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.head_cons, Matrix.tail_cons,
    add_zero, smul_neg, sub_smul]
  have h := congrArg (fun v : ℂ => (l1-l2) • v) hh
  simp only [smul_add, sub_smul, smul_neg] at h
  rw [← sub_eq_zero] at h
  convert h using 1
  abel

private theorem arcDirection_neg (z : ℝ) (n : ℂ) (i : Fin 3) :
    arcDirection z (-n) i = -(arcDirection z n i) := by
  fin_cases i <;> simp [arcDirection,mul_neg]

theorem mesh_load_balance {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (p q : ℝ) (n : ℂ) (l1 l2 c : ℝ) (k : ℕ) :
    ∑ i, meshLoad z p q n l1 l2 c k i = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ i, atomLoad z n l1 l2 c i) + ∑ i : Fin 2 × Fin (k+1) × Fin 3,
    meshLoad z p q n l1 l2 c k (.inr i) = 0
  rw [atom_load_balance hz0 hz1,zero_add,Fintype.sum_prod_type,Fin.sum_univ_two]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp [meshLoad,arcNormal,hne,arcDirection_neg,Finset.sum_neg_distrib]

private theorem atom_work_eq {z : ℝ} {K : Set ℂ} {n : ℂ} {pt : Mark → ℂ}
    (hc : S29.Contacts (legA z) (legB z) K n pt) (l1 l2 c : ℝ) :
    (∑ i, dot (atomLoad z n l1 l2 c i) (pt (atomMark i))) =
      l1*supportCost (legA z) (legB z) K n + l2*supportCost (legA z) (legB z) K (-n) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,atomLoad,atomMark,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.head_cons,Matrix.tail_cons,add_zero,
    smul_dot,S29.firstBasis,S29.secondBasis,← smul_neg,neg_mul,mul_neg,hc.at_F,hc.at_M,
    hc.at_T,hc.at_p,hc.at_q,hc.at_r,hc.at_s,supportCost]
  ring

private theorem arc_work_eq {z : ℝ} {K : Set ℂ} {n : ℂ} {pt : Fin 3 → ℂ}
    (hc : ∀ j, dot (arcDirection z n j) (pt j) = support K (arcDirection z n j)) (w : ℝ) :
    (∑ j, dot ((w*arcWeight z j) • arcDirection z n j) (pt j)) =
      w*supportCost (legA z) (legB z) K n := by
  simp_rw [smul_dot,hc]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,arcDirection,arcWeight,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.head_cons,Matrix.tail_cons,
    add_zero,supportCost]
  ring

/-- Once every tail has norm at most one, the atomic masses and the two
arc windows give their combined length bound at the common support threshold. -/
theorem mesh_load_work_bound {z p q m l1 l2 c : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hpq : p ≤ q) (hwidth : q-p ≤ Real.pi/2)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (n : ℂ) (k : ℕ)
    (x : ℕ → ℂ) (visit : ForceSource k → ℕ) (N : ℕ) {K : Set ℂ}
    (hvisit : ∀ j, visit j ≤ N)
    (hs₁ : m ≤ supportCost (legA z) (legB z) K n)
    (hs₂ : m ≤ supportCost (legA z) (legB z) K (-n))
    (pt : Mark → ℂ) (hc : S29.Contacts (legA z) (legB z) K n pt)
    (hatom : ∀ j, x (visit (.inl j)) = pt (atomMark j))
    (harc : ∀ σ i j, dot (arcNormal z p q n σ i j) (x (visit (.inr (σ,i,j)))) =
      support K (arcNormal z p q n σ i j))
    (hsarc : ∀ σ : Fin 2, ∀ i : Fin (k+1), m ≤ supportCost (legA z) (legB z) K
      ((if σ = 0 then 1 else -1)*cis (meshMidpoint p q k i.val)*n))
    (hprefix : ∀ j < N, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j),
      meshLoad z p q n l1 l2 c k i‖ ≤ 1) :
    (l1+l2+2*((k : ℝ)+1)*meshWeight p q k)*m ≤
      ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  have hw := meshWeight_nonneg hpq hwidth k
  have h := finite_sources_work_le x visit _ N 1 hvisit
    (mesh_load_balance hz0 hz1 p q n l1 l2 c k) hprefix
  rw [one_mul,Fintype.sum_sum_type] at h
  simp only [meshLoad,hatom,atom_work_eq hc] at h
  rw [Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type,arcNormal,arc_work_eq (harc _ _) (meshWeight p q k)] at h
  have harcSum : (∑ _ : Fin 2, ∑ _ : Fin (k+1), meshWeight p q k*m) ≤
      ∑ σ : Fin 2, ∑ i : Fin (k+1), meshWeight p q k*supportCost (legA z) (legB z) K
        ((if σ = 0 then 1 else -1)*cis (meshMidpoint p q k i.val)*n) := by
    exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hsarc σ i) hw
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at harcSum
  norm_num only [Nat.cast_zero,zero_add,one_add_one_eq_two] at harcSum
  calc
    _ = (l1*m+l2*m) + 2*((k : ℝ)+1)*(meshWeight p q k*m) := by ring
    _ ≤ _ := (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs₁ hl1)
      (mul_le_mul_of_nonneg_left hs₂ hl2)) (by simpa only [mul_assoc] using harcSum)).trans h

end Bellman.SO2.S28
