import Bellman.RightPilot.Arc25.SmallCoefficientChecks0
import Bellman.RightPilot.Arc25.SmallCoefficientChecks1
import Bellman.RightPilot.Arc25.SmallCoefficientChecks2
import Bellman.RightPilot.Arc25.SmallCoefficientChecks3
import Bellman.RightPilot.Arc25.SmallCoefficientChecks4
import Bellman.RightPilot.Arc25.SmallCoefficientChecks5
import Bellman.RightPilot.Arc25.SmallCoefficientChecks6
import Bellman.RightPilot.Arc25.SmallCoefficientChecks7

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25.SmallCoefficients

theorem checked (j : Fin 40) : check j = true := by
  by_cases h0 : j.val < 5
  · let i : Fin 5 := ⟨j.val - 0, by omega⟩
    have he : (⟨i.val + 0, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked0 i
  by_cases h1 : j.val < 10
  · let i : Fin 5 := ⟨j.val - 5, by omega⟩
    have he : (⟨i.val + 5, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked1 i
  by_cases h2 : j.val < 15
  · let i : Fin 5 := ⟨j.val - 10, by omega⟩
    have he : (⟨i.val + 10, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked2 i
  by_cases h3 : j.val < 20
  · let i : Fin 5 := ⟨j.val - 15, by omega⟩
    have he : (⟨i.val + 15, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked3 i
  by_cases h4 : j.val < 25
  · let i : Fin 5 := ⟨j.val - 20, by omega⟩
    have he : (⟨i.val + 20, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked4 i
  by_cases h5 : j.val < 30
  · let i : Fin 5 := ⟨j.val - 25, by omega⟩
    have he : (⟨i.val + 25, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked5 i
  by_cases h6 : j.val < 35
  · let i : Fin 5 := ⟨j.val - 30, by omega⟩
    have he : (⟨i.val + 30, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> omega)
    simpa only [he] using checked6 i

  let i : Fin 5 := ⟨j.val - 35, by have := j.isLt; omega⟩
  have he : (⟨i.val + 35, by omega⟩ : Fin 40) = j := Fin.ext (by dsimp [i] <;> have := j.isLt <;> omega)
  simpa only [he] using checked7 i

theorem bounds {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    lam1 z (yRoot z) + lam2 z (yRoot z) ∈ Icc (92/100:ℝ) (94/100) ∧
    nu z (yRoot z) ∈ Icc (579/1000:ℝ) (59/100) ∧
    eta z (yRoot z) ∈ Icc (483/1000:ℝ) (489/1000) ∧
    lam1 z (yRoot z) ≤ 957/1000 ∧ lam2 z (yRoot z) ≤ 0 := by
  obtain ⟨j,hj⟩ := cover hz
  exact cell_bounds j hj (checked j) (by linarith only [hz.1]) (by linarith only [hz.2])

end Bellman.RightPilot.Arc25.SmallCoefficients

