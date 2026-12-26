import Bellman.SO2.S27.ContinuousBarriers
import Bellman.SO2.S27.MeshCalibration
import Bellman.SO2.S28.MeshLower

namespace Bellman.SO2.S27
open Set

theorem slot_normal {z : ℝ} (hz : z ∈ Ioo 0 1) (α φ : ℝ)
    (σ : Fin 2) (j : Fin 3) :
    forestDirection z ((if σ = 0 then 1 else -1)*cis α*cis φ) j =
      cis (φ+(S28.meshSlot σ j).angle (S28.theta z) α) := by
  let θ := S28.theta z
  have hX : firstNormal (legA z) (legB z) = cis (θ+Real.pi/2) := by
    apply Complex.ext <;> simp [θ,firstNormal,Real.cos_add,Real.sin_add,S28.theta_sin hz,S28.theta_cos hz]
  have hE : secondNormal (legA z) (legB z) = cis (θ+Real.pi) := by
    apply Complex.ext <;> simp [θ,secondNormal,Real.cos_add,Real.sin_add,S28.theta_sin hz,S28.theta_cos hz]
  fin_cases σ <;> fin_cases j
  · change (1:ℂ)*cis α*cis φ = cis (φ+(α+2*Real.pi))
    rw [one_mul,← cis_add,show φ+(α+2*Real.pi)=α+φ+2*Real.pi by ring,cis_periodic]
  · change firstNormal (legA z) (legB z)*((1:ℂ)*cis α*cis φ) = cis (φ+(α+θ+Real.pi/2))
    rw [one_mul,hX,←cis_add,←cis_add]; congr 1; ring
  · change secondNormal (legA z) (legB z)*((1:ℂ)*cis α*cis φ) = cis (φ+(α+θ+Real.pi))
    rw [one_mul,hE,←cis_add,←cis_add]; congr 1; ring
  · change ((-1:ℂ)*cis α*cis φ) = cis (φ+(α+Real.pi))
    rw [←cis_pi,←cis_add,←cis_add]; congr 1; ring
  · change firstNormal (legA z) (legB z)*((-1:ℂ)*cis α*cis φ) = cis (φ+(α+θ+3*Real.pi/2))
    rw [hX,←cis_pi,←cis_add,←cis_add,←cis_add]; congr 1; ring
  · change secondNormal (legA z) (legB z)*((-1:ℂ)*cis α*cis φ) = cis (φ+(α+θ))
    rw [hE,←cis_pi,←cis_add,←cis_add,←cis_add,
      show (θ+Real.pi)+(Real.pi+α+φ) = (φ+(α+θ))+2*Real.pi by ring,cis_periodic]

/-- A mixed mesh has actual supports in the required weak time windows. -/
theorem exists_chronological_arc_mesh (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) {xs : List ℂ} (A : S28.Anchors xs)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {pt : Fin 25 → ℂ}
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hmem : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first)
    (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (hcore : let v := fun i => xs.idxOf (pt i)
      v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8)
    (k : ℕ) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    ∃ arc : ArcSource k → ℂ, (∀ a, arc a ∈ xs) ∧
      (∀ (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3),
        let n := forestDirection z (meshNormal p q (cis A.angle) σ i) j
        dot n (arc (σ,i,j)) = support {x | x ∈ xs} n) ∧
      ∀ σ i j, (S28.meshSlot σ j).barrier A.first.val A.middle.val (xs.idxOf (arc (σ,i,j))) := by
  classical
  intro l p q
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hB : legB z < Real.sin (Real.pi/4) := by
    rw [Real.sin_pi_div_four]
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hz.1.le,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hθ : S28.theta z ∈ Ioo 0 (Real.pi/4) := ⟨(S28.theta_mem hz).1,
    (Real.arcsin_lt_iff_lt_sin' (show Real.pi/4 ∈ Ioc (-(Real.pi/2)) (Real.pi/2)
      from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)).mpr hB⟩
  have hp : -S28.theta z ≤ p := by
    change -Real.arcsin (legB z) ≤ -2*Real.arcsin (legB z)-(branchAngles z).1
    linarith only [(branch_angle_constraints z).2.1]
  have hpq : p < q := strict_branch_arc z hleft
  have hq : q < 0 := (arc_angle_order z).2
  have hnE (σ : Fin 2) (i : Fin (k+1)) (j : Fin 3) :
      forestDirection z (meshNormal p q (cis A.angle) σ i) j =
      cis (A.angle+(S28.meshSlot σ j).angle (S28.theta z) (meshMidpoint p q k i.val)) :=
    slot_normal hz _ _ σ j
  obtain ⟨arc,hArc⟩ := Classical.axiomOfChoice (fun a : ArcSource k =>
    support_attained ((List.finite_toSet xs).isCompact) ⟨xs.get A.first,List.get_mem ..⟩
      (forestDirection z (meshNormal p q (cis A.angle) a.1 a.2.1) a.2.2))
  refine ⟨arc,fun a => (hArc a).1,fun σ i j => (hArc (σ,i,j)).2,?_⟩
  intro σ i j
  have hθi : meshMidpoint p q k i.val ∈ Ioo (-S28.theta z) 0 :=
    ⟨hp.trans_lt (meshMidpoint_mem hpq k i).1,(meshMidpoint_mem hpq k i).2.trans hq⟩
  have hh := (hArc (σ,i,j)).2
  rw [hnE] at hh
  exact actual_weak_arc_barrier A hz hθ hθi hpt hmem hF hM hT hn he hmin hcore
    (S28.meshSlot σ j) (hArc (σ,i,j)).1
    (fun y hy => (dot_le_support (List.finite_toSet xs).isCompact hy _).trans_eq hh.symm)

end Bellman.SO2.S27
