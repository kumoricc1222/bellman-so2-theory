import Bellman.SO2.S27.FiniteGateFirstCell
import Bellman.SO2.S27.OrderMasks

namespace Bellman.SO2.S27.FiniteGateFirstCell
open Set

def checkedRows : List (GateRow × List Gate) :=
  [(row0,gates0),(row1,gates1),(row2,gates2),(row3,gates3)]

def alphabet17 : List (Fin 25) := [0,2,3,5,7,8,9,11,12,14,15,17,19,20,21,23,24]
def alphabet19 : List (Fin 25) := [0,2,3,4,5,7,8,9,11,12,14,15,16,17,19,20,21,23,24]

def alphabet (i : ℕ) : List (Fin 25) := if i = 9 then alphabet19 else alphabet17

theorem all_alphabets : checkedRows.all (fun r =>
    r.2.zipIdx.all (fun (g,i) => g.alphabetCheck (alphabet i))) = true := by decide +kernel

theorem exists_checked_row (z : Icc (1/4 : ℝ) S28.e27) (h : (z:ℝ) ≤ 1251/5000) :
    ∃ (r : GateRow) (gs : List Gate), (r,gs) ∈ checkedRows ∧
      r.Z.Contains (z:ℝ) ∧ r.check gs = true := by
  by_cases h₀ : (z:ℝ) ≤ 5001/20000
  · refine ⟨row0,gates0,by simp [checkedRows],?_,checked0⟩
    simpa only [row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      And.intro z.2.1 h₀
  by_cases h₁ : (z:ℝ) ≤ 2501/10000
  · refine ⟨row1,gates1,by simp [checkedRows],?_,checked1⟩
    simpa only [row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      And.intro (lt_of_not_ge h₀).le h₁
  by_cases h₂ : (z:ℝ) ≤ 5003/20000
  · refine ⟨row2,gates2,by simp [checkedRows],?_,checked2⟩
    simpa only [row2,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      And.intro (lt_of_not_ge h₁).le h₂
  · refine ⟨row3,gates3,by simp [checkedRows],?_,checked3⟩
    simpa only [row3,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      And.intro (lt_of_not_ge h₂).le h

end Bellman.SO2.S27.FiniteGateFirstCell
