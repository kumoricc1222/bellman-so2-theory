import Bellman.SO2.S28.MeshLower
import Bellman.SO2.S28.CleanMesh

/-! Move a supported traversal to its upper-normal frame and expand a
mesh cut into its seven atomic and six arc contributions. -/
namespace Bellman.SO2.S28

open Set

private theorem atomA_basis {z : ℝ} (hz : z ∈ parameterBand) :
    S29.firstBasis z 1 = -atomA z := by
  have ha := legA_sq (show z ≤ 1 by linarith only [hz.2])
  apply Complex.ext
  · simp [atomA,S29.firstBasis,secondNormal,← ha,pow_two]
  · simp [atomA,S29.firstBasis,secondNormal,mul_comm]

private theorem atomB_basis {z : ℝ} (hz : z ∈ parameterBand) :
    S29.secondBasis z 1 = -atomB z := by
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  apply Complex.ext
  · simp [atomB,S29.secondBasis,firstNormal,← pow_two,hb]
  · simp [atomB,S29.secondBasis,firstNormal,mul_comm]

theorem meshLoad_in_frame (z p q : ℝ) (n : ℂ) (l1 l2 c : ℝ) (k : ℕ)
    (src : ForceSource k) :
    meshLoad z p q n l1 l2 c k src = meshLoad z p q 1 l1 l2 c k src*n := by
  cases src with
  | inl j =>
    fin_cases j <;> simp [meshLoad,atomLoad,S29.firstBasis,S29.secondBasis,
      Complex.real_smul] <;> ring
  | inr j =>
    rcases j with ⟨σ,i,j⟩
    fin_cases j <;> simp [meshLoad,arcNormal,arcDirection,Complex.real_smul] <;> ring

theorem mesh_prefix_norm_in_frame (z p q : ℝ) {n : ℂ} (hn : ‖n‖ = 1)
    (l1 l2 c : ℝ) (k : ℕ) (S : Finset (ForceSource k)) :
    ‖∑ src ∈ S, meshLoad z p q n l1 l2 c k src‖ =
      ‖∑ src ∈ S, meshLoad z p q 1 l1 l2 c k src‖ := by
  simp only [meshLoad_in_frame z p q n l1 l2 c k,← Finset.sum_mul,norm_mul,hn,mul_one]

noncomputable def cutAtom (visit : Fin 7 → ℕ) (cut : ℕ) (j : Fin 7) (v : ℂ) : ℂ :=
  if visit j ≤ cut then v else 0

noncomputable def cutArc {k : ℕ} (p q : ℝ) (visit : ForceSource k → ℕ)
    (cut : ℕ) (σ : Fin 2) (j : Fin 3) (v : ℂ) : ℂ :=
  chosen (selectMass p q (fun i => decide (visit (.inr (σ,i,j)) ≤ cut)))
    (fun i => meshMidpoint p q k i.val) v

theorem mesh_prefix_expansion {z : ℝ} (hz : z ∈ parameterBand) (p q l1 l2 c : ℝ)
    (k : ℕ) (visit : ForceSource k → ℕ) (cut : ℕ) :
    let C (i : Fin 7) (v : ℂ) := cutAtom (fun j => visit (.inl j)) cut i v
    let F := cutArc p q visit cut
    (∑ src ∈ Finset.univ.filter (fun src => visit src ≤ cut),
      meshLoad z p q 1 l1 l2 c k src) =
    C 0 (c : ℂ) + C 1 (-(l2 : ℂ)) + C 2 ((l1-c : ℝ) : ℂ) +
    C 3 (l2 • atomA z) + C 4 (-(l1 • atomB z)) + C 5 (-(l1 • atomA z)) +
    C 6 (l2 • atomB z) +
    (F 0 0 1 - F 0 1 (atomB z) - F 0 2 (atomA z) -
      F 1 0 1 + F 1 1 (atomB z) + F 1 2 (atomA z)) := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  have atom (j : Fin 7) : (if visit (.inl j) ≤ cut then
      meshLoad z p q 1 l1 l2 c k (.inl j) else 0) =
      cutAtom (fun j => visit (.inl j)) cut j (atomLoad z 1 l1 l2 c j) := rfl
  simp only [atom]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,atomLoad,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.head_cons,Matrix.tail_cons,
    add_zero,smul_neg,atomA_basis hz,atomB_basis hz,neg_neg,Complex.real_smul,mul_one]
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp_rw [Fintype.sum_prod_type,Fin.sum_univ_three,Finset.sum_add_distrib]
  have hN (σ : Fin 2) (j : Fin 3) (v : ℂ)
      (h : ∀ i : Fin (k+1), meshLoad z p q 1 l1 l2 c k (.inr (σ,i,j)) =
        (meshWeight p q k) • (cis (meshMidpoint p q k i.val)*v)) :
      (∑ i : Fin (k+1), if visit (.inr (σ,i,j)) ≤ cut then
        meshLoad z p q 1 l1 l2 c k (.inr (σ,i,j)) else 0) =
        cutArc p q visit cut σ j v := by
    unfold cutArc chosen
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : visit (.inr (σ,i,j)) ≤ cut <;> simp [hi,h,selectMass]
  have h0 (i : Fin (k+1)) :
      meshLoad z p q 1 l1 l2 c k (.inr (0,i,0)) =
        meshWeight p q k • (cis (meshMidpoint p q k i.val)*1) := by
    simp [meshLoad,arcNormal,arcDirection,arcWeight]
  have h1 (i : Fin (k+1)) :
      meshLoad z p q 1 l1 l2 c k (.inr (0,i,1)) =
        meshWeight p q k • (cis (meshMidpoint p q k i.val)*(-atomB z)) := by
    have hh : legB z • firstNormal (legA z) (legB z) = -atomB z := by
      simpa only [S29.secondBasis,mul_one] using atomB_basis hz
    simp only [meshLoad,arcNormal,arcDirection,arcWeight,ite_true,mul_one,one_mul,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue]
    rw [← hh]
    simp [Complex.real_smul]
    ring
  have h2 (i : Fin (k+1)) :
      meshLoad z p q 1 l1 l2 c k (.inr (0,i,2)) =
        meshWeight p q k • (cis (meshMidpoint p q k i.val)*(-atomA z)) := by
    have hh : legA z • secondNormal (legA z) (legB z) = -atomA z := by
      simpa only [S29.firstBasis,mul_one] using atomA_basis hz
    simp only [meshLoad,arcNormal,arcDirection,arcWeight,ite_true,mul_one,one_mul,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue]
    rw [← hh]
    simp [Complex.real_smul]
    ring
  have flip (i : Fin (k+1)) (j : Fin 3) :
      meshLoad z p q 1 l1 l2 c k (.inr (1,i,j)) =
        -meshLoad z p q 1 l1 l2 c k (.inr (0,i,j)) := by
    fin_cases j <;> simp [meshLoad,arcNormal,arcDirection,mul_neg]
  -- Regroup the six arc sums by their endpoint direction.
  have hcneg (σ : Fin 2) (j : Fin 3) (v : ℂ) :
      cutArc p q visit cut σ j (-v) = -cutArc p q visit cut σ j v := by
    simp [cutArc,chosen,mul_neg,smul_neg,Finset.sum_neg_distrib]
  rw [hN 0 0 1 h0,hN 0 1 (-atomB z) h1,hN 0 2 (-atomA z) h2,
    hN 1 0 (-1) (fun i => by rw [flip,h0,mul_one,mul_neg_one,smul_neg]),
    hN 1 1 (atomB z) (fun i => by rw [flip,h1,mul_neg,smul_neg,neg_neg]),
    hN 1 2 (atomA z) (fun i => by rw [flip,h2,mul_neg,smul_neg,neg_neg])]
  simp only [hcneg,Complex.real_smul,Complex.ofReal_sub,
    show (1 : Fin 6).succ = (2 : Fin 7) from rfl,
    show (1 : Fin 5).succ.succ = (3 : Fin 7) from rfl,
    show (1 : Fin 4).succ.succ.succ = (4 : Fin 7) from rfl,
    show (1 : Fin 3).succ.succ.succ.succ = (5 : Fin 7) from rfl,
    show (1 : Fin 2).succ.succ.succ.succ.succ = (6 : Fin 7) from rfl]
  abel

end Bellman.SO2.S28
