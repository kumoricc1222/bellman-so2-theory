import Bellman.RightPilot.Arc25.Domain
import Bellman.RightPilot.Arc25.ThreeRuns
import Bellman.RightPilot.Arc25.RowBounds

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Cell

abbrev Preconditioner := Matrix (Fin 3) (Fin 3) ℚ

def UniqueRoot (c : Cell) : Prop :=
  ∀ z, c.Z.Contains z →
    ∃! x : Vec, c.Contains z (x 0) (x 1) (x 2) ∧ Root z (x 0) (x 1) (x 2)

def collect {α : Type} (f : Fin 3 → Option α) : Option (Fin 3 → α) := do
  let a ← f 0
  let b ← f 1
  let d ← f 2
  return ![a,b,d]

theorem collect_spec {α : Type} {f : Fin 3 → Option α} {v : Fin 3 → α}
    (h : collect f = some v) : ∀ i, f i = some (v i) := by
  simp [collect, Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,b,hb,d,hd,rfl⟩ := h
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hd

noncomputable def rootCheck (c : Cell) (Q : Preconditioner) : Option Bool := do
  let T ← collect (runXYZ c.Z c.sides)
  let U ← collect (runZ c.Z c.centerBoxes)
  let V ← collect (runZ (GridInterval.point (mid c.Z)) c.centerBoxes)
  return decide c.admissible && RowBounds.rowsOK Q (fun i j => (T i).slope j)
    (fun i => (U i).slope 0) (fun i => (V i).val) c.radii (rad c.Z)

theorem rootCheck_sound {c : Cell} {Q : Preconditioner}
    (h : c.rootCheck Q = some true) : c.UniqueRoot := by
  simp only [rootCheck, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨T,hT,U,hU,V,hV,ha,hr⟩ := h
  have hm : c.Z.Contains (mid c.Z : ℝ) := by
    rw [mid_rad, sub_self, abs_zero]
    exact_mod_cast ha.2.1
  intro z hz
  apply lift_unique ha hz
  refine RowBounds.rows_root system {t | c.Z.Contains t} (mid c.Z) c.center Q
    (fun i j => (T i).slope j) (fun i => (U i).slope 0) (fun i => (V i).val)
    c.radii (rad c.Z) ha.1 ha.2.1 hr ?_ ?_ ?_ (fun _ ht => mid_rad.mp ht) z hz
  · intro t ht x hx y hy
    exact runXYZ_sound (collect_spec hT) ht (domain_iff.mp hx) (domain_iff.mp hy)
  · intro t ht
    obtain ⟨d,hd⟩ := runZ_sound (collect_spec hU) ht hm c.center_mem
    exact ⟨d,fun i => (hd i).1,fun i => (hd i).2⟩
  · exact runZ_center (collect_spec hV) (GridInterval.point_sound _) c.center_mem

end Bellman.RightPilot.Arc25.Cell
