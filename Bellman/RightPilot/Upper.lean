import Bellman.RightPilot.Exact
import Bellman.SO2.MasterTheorem
import Bellman.SO2.S26.ToEventExact

open Set Bellman.SO2 Bellman.Specialization
namespace Bellman.RightPilot

theorem exact26 {z : ℝ} (h : S26.zEvent ≤ z) (u : z ≤ 1/4) :
    Solves z (S26.zPath z) (S26.totalLength z) := by
  have hz := S26.zEvent_mem_slab.1.trans h
  have hp : 0 < z := by linarith only [hz]
  have e := S26.optimum_eq_above_event h u
  exact of_attained hp (by linarith only [u])
    (S26.zPath_escapes (by linarith only [hz]) u)
    ((S26.length_zPath hp (by linarith only [u])).trans e.symm) e

theorem exact27 (p : Icc (1/4 : ℝ) S28.e27) :
    Solves p (S27.candidate p)
      (S28.s27Length p (S27.branchAngles p).1 (S27.branchAngles p).2) := by
  have hp : 0 < (p : ℝ) := by linarith only [p.2.1]
  have hu : (p : ℝ) ≤ 1/2 := by linarith only [p.2.2, S28.e27_mem_Ioo.2]
  exact of_attained hp hu (S27.candidate_escapes p)
    (S27.candidate_is_optimal p).symm (S27.exact p)

theorem exact28 (p : Icc S28.e27 S29.e28) :
    Solves p (S28.candidate p)
      (S28.atlasLength p (S28.branchAngles p).1 (S28.branchAngles p).2) := by
  have hp : 0 < (p : ℝ) := by linarith only [p.2.1, S28.e27_mem_Ioo.1]
  have hu : (p : ℝ) ≤ 1/2 := by linarith only [p.2.2, S29.e28_spec.1.2]
  have e := S28.exact_optimum p
  exact of_attained hp hu (S28.candidate_globally_optimal p).1
    ((S28.length_candidate p).trans e.symm) e

/-- Equalities go to the branch on the left. Both adjacent closed-interval
theorems still apply at each transition. -/
noncomputable def solution (z : ℝ) : Curve × ℝ :=
  if h : z ≤ 1/4 then (S26.zPath z, S26.totalLength z)
  else if j : z ≤ S28.e27 then
    let p : Icc (1/4 : ℝ) S28.e27 := ⟨z, (lt_of_not_ge h).le, j⟩
    (S27.candidate p, S28.s27Length z (S27.branchAngles p).1 (S27.branchAngles p).2)
  else if k : z ≤ S29.e28 then
    let p : Icc S28.e27 S29.e28 := ⟨z, (lt_of_not_ge j).le, k⟩
    (S28.candidate p, S28.atlasLength z (S28.branchAngles p).1 (S28.branchAngles p).2)
  else (S29.zPath z, 3 * Real.sqrt z / Real.sqrt (1 + 8*z))

/-- The lower endpoint is a weight event, not a claim of a shape transition. -/
theorem upper_solution {z : ℝ} (h : S26.zEvent ≤ z) (u : z ≤ 1/2) :
    Solves z (solution z).1 (solution z).2 := by
  unfold solution
  by_cases a : z ≤ 1/4
  · simp only [dif_pos a]
    exact exact26 h a
  simp only [dif_neg a]
  by_cases b : z ≤ S28.e27
  · simp only [dif_pos b]
    exact exact27 ⟨z, (lt_of_not_ge a).le, b⟩
  simp only [dif_neg b]
  by_cases c : z ≤ S29.e28
  · simp only [dif_pos c]
    exact exact28 ⟨z, (lt_of_not_ge b).le, c⟩
  simp only [dif_neg c]
  exact exact29 (lt_of_not_ge c).le u

end Bellman.RightPilot
