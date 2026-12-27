import Bellman.RightPilot.Arc24.Left.Cells
import Bellman.RightPilot.Arc24.Left.Original
import Bellman.RightPilot.Arc24.Segments.Tail

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Left
open Arc25 Segments

/-- The cell test does not depend on which of the two branches supplies
the ambient uniqueness theorem. Its only inputs here are box membership
and the actual auxiliary coordinate. -/
private theorem positive_on {c : Cell} {f : Formula} (hf : Band.posOn c f = true)
    {z : ℝ} (ht : c.Z.Contains z) (hm : selected z ∈ c.domain) (hz : z ∈ interval) :
    0 < f.eval ![z,selected z 0, selected z 1,0] := by
  unfold Band.posOn at hf
  cases he : Band.encloses c f with
  | none => simp [he] at hf
  | some J =>
    have hp : 0 < J.lo := by simpa [he] using hf
    suffices hj : J.Contains (f.eval ![z,selected z 0,selected z 1,0]) from
      (div_pos (by exact_mod_cast hp) GridInterval.grid_positive).trans_le
        (GridInterval.contains_iff.mp hj).1
    simp only [Band.encloses,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at he
    obtain ⟨t,ht',rfl⟩ := he
    let w : Fin 4 → ℝ := ![z,selected z 0, selected z 1,0]
    have h (i : Fin 4) :
        ((![SlopeBox.const c.Z,SlopeBox.const c.P,SlopeBox.const c.Q,SlopeBox.const c.R] :
          Fin 4 → SlopeBox (Fin 1)) i).Encloses 0 0 (w i) (w i) := by
      have hx := (Cell.domain_coords ht).mp hm
      fin_cases i
      · exact SlopeBox.const_sound _ ht
      · exact SlopeBox.const_sound _ hx.2.1
      · exact SlopeBox.const_sound _ hx.2.2.1
      · exact SlopeBox.const_sound _ (show c.R.Contains 0 from (forces hz).2.2 ▸ hx.2.2.2)
    exact (Formula.sound h ht').1

def passes (c : Cell) := Segments.good c && Band.posOn c vTerm && Band.posOn c ellTerm

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

theorem all_pass : cells.all passes = true := by decide +kernel

theorem other_positive {z v h ℓ : ℝ} (hz : z ∈ interval) (hx : fits z (v,h,ℓ)) :
    0 < v ∧ 0 < ℓ ∧ 0 < tailR z (selected z 0) (selected z 1) v h ℓ ∧
    0 < tailS z (selected z 0) (selected z 1) v := by
  obtain ⟨c,hc,ht,hm⟩ := cover hz
  have g := List.all_eq_true.mp all_pass c hc
  simp only [passes,Segments.good,Bool.and_eq_true] at g
  obtain ⟨⟨⟨ha,hb⟩,hv⟩,he⟩ := g
  obtain ⟨hz',hr⟩ := ranges hz
  have h₁ := lengths_eval hz' hr (den_pos hz) (v := v) (h := h) (ℓ := ℓ) hx
  have h₂ := eval_tail hz' hr (den_pos hz) (v := v) (h := h) (ℓ := ℓ) hx
  exact ⟨(positive_on hv ht hm hz).trans_eq h₁.1, (positive_on he ht hm hz).trans_eq h₁.2.2,
    (positive_on ha ht hm hz).trans_eq h₂.1, (positive_on hb ht hm hz).trans_eq h₂.2⟩

end Bellman.RightPilot.Arc24.Left
