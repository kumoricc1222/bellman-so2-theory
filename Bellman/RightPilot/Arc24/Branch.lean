import Bellman.RightPilot.Arc24.Band
import Bellman.RightPilot.Arc24.Continuity

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25

noncomputable section

def interval := Icc (21/100 : ℝ) (1707/8000)

theorem parameter {z : ℝ} : cell.Z.Contains z ↔ z ∈ interval := by
  rw [GridInterval.contains_iff]
  norm_num [cell, GridInterval.scale, interval, Set.mem_Icc]

theorem domain {x : Vec} :
    x ∈ cell.domain ↔
    x 0 ∈ Icc (296/1000:ℝ) (3145/10000) ∧
    x 1 ∈ Icc (158/1000:ℝ) (168/1000) ∧ x 2 = 0 := by
  have hz : cell.Z.Contains (21/100:ℝ) := parameter.mpr ⟨le_rfl,by norm_num⟩
  rw [Cell.domain_coords hz, Cell.Contains, and_iff_right hz]
  simp only [GridInterval.contains_iff, Set.mem_Icc]
  norm_num [cell, GridInterval.scale, le_antisymm_iff]
  tauto

/-- This is a box uniqueness result for the force equations. The signed
extension beyond the contact event is included. -/
theorem unique {z : ℝ} (hz : z ∈ interval) :
    ∃! x : Vec, x ∈ cell.domain ∧ Equations.system z x = 0 :=
  Box.unique checked (parameter.mpr hz)

open scoped Classical in
def selected (z : ℝ) : Vec :=
  if hz : z ∈ interval then (unique hz).exists.choose else 0

theorem spec {z : ℝ} (hz : z ∈ interval) :
    selected z ∈ cell.domain ∧ Equations.system z (selected z) = 0 := by
  rw [selected, dif_pos hz]
  exact (unique hz).exists.choose_spec

theorem continuous : ContinuousOn selected interval := by
  have h : {z : ℝ | cell.Z.Contains z} = interval := Set.ext fun _ => parameter
  rw [← h]
  exact Box.continuous_branch checked selected fun _ hz => spec (parameter.mp hz)

theorem forces {z : ℝ} (hz : z ∈ interval) :
    Equations.force z (selected z 0) (selected z 1) 0 = 0 ∧
    Equations.force z (selected z 0) (selected z 1) 1 = 0 ∧ selected z 2 = 0 :=
  ⟨congrFun (spec hz).2 0, congrFun (spec hz).2 1, congrFun (spec hz).2 2⟩

/-- Explicit two-variable formulation with no auxiliary coordinate. -/
theorem pair_iff {z χ r : ℝ} (hz : z ∈ interval) :
    (χ ∈ Icc (296/1000:ℝ) (3145/10000) ∧ r ∈ Icc (158/1000:ℝ) (168/1000) ∧
      Equations.force z χ r 0 = 0 ∧ Equations.force z χ r 1 = 0) ↔
    (χ = selected z 0 ∧ r = selected z 1) := by
  constructor
  · rintro ⟨hχ,hr,h₀,h₁⟩
    have he : (![χ,r,0] : Vec) = selected z :=
      (unique hz).unique ⟨domain.mpr ⟨hχ,hr,rfl⟩,
        (Equations.system_zero_iff _ _ _ _).mpr ⟨h₀,h₁,rfl⟩⟩ (spec hz)
    exact ⟨congrFun he 0,congrFun he 1⟩
  · rintro ⟨rfl,rfl⟩
    have hd := domain.mp (spec hz).1
    exact ⟨hd.1,hd.2.1,(forces hz).1,(forces hz).2.1⟩

end
end Bellman.RightPilot.Arc24.Band
