import Bellman.RightPilot.RefinedCoefficientsCheck0
import Bellman.RightPilot.RefinedCoefficientsCheck1
import Bellman.RightPilot.RefinedCoefficientsCheck2
import Bellman.RightPilot.RefinedCoefficientsCheck3

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Refined

private theorem checked (j : Fin 40) : coeffOK j = true := by
  by_cases h0 : j.val < 10
  · have he : (⟨(⟨j.val, h0⟩ : Fin 10).val + 10*0, by omega⟩ : Fin 40) = j :=
      Fin.ext (by simp)
    simpa only [he] using checked0 ⟨j.val, h0⟩
  by_cases h1 : j.val < 20
  · let i : Fin 10 := ⟨j.val-10, by omega⟩
    have he : (⟨i.val + 10*1, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    simpa only [he] using checked1 i
  by_cases h2 : j.val < 30
  · let i : Fin 10 := ⟨j.val-20, by omega⟩
    have he : (⟨i.val + 10*2, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    simpa only [he] using checked2 i
  · let i : Fin 10 := ⟨j.val-30, by omega⟩
    have he : (⟨i.val + 10*3, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i]; omega)
    simpa only [he] using checked3 i

/-- The five scalar enclosures for each parameter cell. -/
theorem coeff_boxes {z : ℝ} (j : Fin 40) (hz : (Z j).Contains z) :
    (Lbox j).Contains (lam1 z (yRoot z) + lam2 z (yRoot z)) ∧
    (Nbox j).Contains (nu z (yRoot z)) ∧ (Ebox j).Contains (eta z (yRoot z)) ∧
    (Abox j).Contains (legA z) ∧ (Bbox j).Contains (legB z) := by
  have hb : boxesOK j = true := by
    have hc := checked j
    simp only [coeffOK, Bool.and_eq_true] at hc
    exact hc.2
  simp only [boxesOK, Bool.and_eq_true] at hb
  have hL := box_sound Scalar.L hz hb.1.1.1.1
  have hN := box_sound nuExpr hz hb.1.1.1.2
  have hE := box_sound etaExpr hz hb.1.1.2
  have hA := box_sound S27.aExpr hz hb.1.2
  have hB := box_sound S27.bExpr hz hb.2
  exact ⟨by simpa only [Lbox, Scalar.L_val] using hL,
    by simpa only [Nbox, Scalar.nuExpr_val] using hN,
    by simpa only [Ebox, Scalar.etaExpr_val] using hE,
    by simpa only [Abox, Scalar.aExpr_val] using hA,
    by simpa only [Bbox, Scalar.bExpr_val] using hB⟩

/-- Uniform coefficient estimates on the lower slab. -/
theorem bounds {z : ℝ} (hz : z ∈ Icc (238/1000 : ℝ) (6/25)) :
    lam1 z (yRoot z) + lam2 z (yRoot z) ∈ Icc (9301/10000 : ℝ) (9558/10000) ∧
    nu z (yRoot z) ∈ Icc (5682/10000 : ℝ) (5831/10000) ∧
    eta z (yRoot z) ∈ Icc (4864/10000 : ℝ) (4935/10000) ∧
    lam1 z (yRoot z) ≤ 95772/100000 ∧
    (1-z)*(lam1 z (yRoot z)+lam2 z (yRoot z))-eta z (yRoot z) ≤ 23475/100000 ∧
    255/1000 ≤ 2*eta z (yRoot z)-(1-z)*(lam1 z (yRoot z)+lam2 z (yRoot z)) := by
  obtain ⟨j, hj⟩ := cover hz
  have hy := root_window j hj
  have hc := checked j
  simp only [coeffOK, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hll, hlu⟩, hnl⟩, hnu⟩, hel⟩, heu⟩, hl1⟩, hh⟩, hd⟩, _⟩
  have h1 := lt_of_gridLo hj hy hll
  have h2 := lt_of_gridHi hj hy hlu
  have h3 := lt_of_gridLo hj hy hnl
  have h4 := lt_of_gridHi hj hy hnu
  have h5 := lt_of_gridLo hj hy hel
  have h6 := lt_of_gridHi hj hy heu
  have h7 := lt_of_gridHi hj hy hl1
  have h8 := lt_of_gridHi hj hy hh
  have h9 := lt_of_gridLo hj hy hd
  rw [Scalar.L_val] at h1 h2
  rw [Scalar.nuExpr_val] at h3 h4
  rw [Scalar.etaExpr_val] at h5 h6
  rw [Scalar.lam1Expr_val] at h7
  rw [H_val] at h8
  rw [D_val] at h9
  push_cast at *
  exact ⟨⟨h1.le,h2.le⟩, ⟨h3.le,h4.le⟩, ⟨h5.le,h6.le⟩, h7.le,h8.le,h9.le⟩

end Bellman.RightPilot.Refined
