import Bellman.RightPilot.RefinedSmallDerivativeCheck0
import Bellman.RightPilot.RefinedSmallDerivativeCheck1
import Bellman.RightPilot.RefinedSmallDerivativeCheck2
import Bellman.RightPilot.RefinedSmallDerivativeCheck3
import Bellman.RightPilot.RefinedSmallDerivativeCheck4
import Bellman.RightPilot.RefinedSmallDerivativeCheck5
import Bellman.RightPilot.RefinedSmallDerivativeCheck6
import Bellman.RightPilot.RefinedSmallDerivativeCheck7

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.RightPilot.Refined Bellman.RightPilot.RefinedDerivativeData
open Bellman.RightPilot.RefinedSmallDerivativeBase Bellman.RightPilot.SmallDerivative
namespace Bellman.RightPilot.RefinedSmallDerivative

private theorem checked (j : Fin 40) :
    (Box Scalar.L (Z j) (Y j) (CL j).lo (CL j).hi ∧
     Box nuExpr (Z j) (Y j) (CN j).lo (CN j).hi ∧
     Box etaExpr (Z j) (Y j) (CE j).lo (CE j).hi) ∧
    (∀ k : Fin 4, ∀ m ∈ masks, (normDerivBound (bb j k) (ww j k) (dd j) m).hi < 0) := by
  by_cases h0 : j.val < 5
  · let i : Fin 5 := ⟨j.val, by omega⟩
    have he : (⟨i.val+0, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    exact ⟨by simpa only [he] using checked0 i, by simpa only [he] using derivChecked0 i⟩
  by_cases h1 : j.val < 10
  · let i : Fin 5 := ⟨j.val-5, by omega⟩
    have he : (⟨i.val+5, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked1 i, by simpa only [he] using derivChecked1 i⟩
  by_cases h2 : j.val < 15
  · let i : Fin 5 := ⟨j.val-10, by omega⟩
    have he : (⟨i.val+10, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked2 i, by simpa only [he] using derivChecked2 i⟩
  by_cases h3 : j.val < 20
  · let i : Fin 5 := ⟨j.val-15, by omega⟩
    have he : (⟨i.val+15, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked3 i, by simpa only [he] using derivChecked3 i⟩
  by_cases h4 : j.val < 25
  · let i : Fin 5 := ⟨j.val-20, by omega⟩
    have he : (⟨i.val+20, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked4 i, by simpa only [he] using derivChecked4 i⟩
  by_cases h5 : j.val < 30
  · let i : Fin 5 := ⟨j.val-25, by omega⟩
    have he : (⟨i.val+25, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked5 i, by simpa only [he] using derivChecked5 i⟩
  by_cases h6 : j.val < 35
  · let i : Fin 5 := ⟨j.val-30, by omega⟩
    have he : (⟨i.val+30, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    exact ⟨by simpa only [he] using checked6 i, by simpa only [he] using derivChecked6 i⟩
  let i : Fin 5 := ⟨j.val-35, by omega⟩
  have he : (⟨i.val+35, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
  exact ⟨by simpa only [he] using checked7 i, by simpa only [he] using derivChecked7 i⟩

theorem compact_boxes {z : ℝ} (j : Fin 40) (hz : (Z j).Contains z) :
    (CL j).Contains (lam1 z (yRoot z)+lam2 z (yRoot z)) ∧
    (CN j).Contains (nu z (yRoot z)) ∧ (CE j).Contains (eta z (yRoot z)) := by
  have h := (checked j).1
  have hy := Refined.root_window j hz
  have hl := h.1.sound hz hy
  have hn := h.2.1.sound hz hy
  have he := h.2.2.sound hz hy
  rw [Scalar.L_val] at hl
  rw [Scalar.nuExpr_val] at hn
  rw [Scalar.etaExpr_val] at he
  exact ⟨hl,hn,he⟩

theorem critical_neg {z σ : ℝ} (hz : z ∈ Icc (238/1000:ℝ) (6/25))
    (hs : σ ∈ Icc (0:ℝ) (1/100)) : ∀ m ∈ masks,
      ∃ q, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) q σ ∧ q < 0 := by
  obtain ⟨j,hj⟩ := cover hz
  obtain ⟨k,hk⟩ := ti_cover hs
  obtain ⟨hl,hn,he⟩ := compact_boxes j hj
  obtain ⟨ha,hb⟩ := ab_sound hz
  intro m hm
  exact negative_of_boxes (show z ∈ Ioo (0:ℝ) 1 by constructor <;> linarith only [hz.1,hz.2])
    (bb j k) (ww j k) (dd j) (bb_sound j k hj ha hb hk)
    (ww_sound j k hl hn he ha hk) (dd_sound j ha) m ((checked j).2 k m hm)

end Bellman.RightPilot.RefinedSmallDerivative
