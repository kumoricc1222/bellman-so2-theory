import Bellman.SO2.S27.FiniteCalibration
import Bellman.SO2.ZonotopeCheck
import Mathlib.Data.List.FinRange

namespace Bellman.SO2.S27

theorem forceAtLabel_in_frame (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ) (j : Fin 25) :
    forceAtLabel z l q n w split j = forceAtLabel z l q 1 w split j * n := by
  have h (i : AtomicSource) :
      sourceForce z l q n w split i = sourceForce z l q 1 w split i*n := by
    cases i with
    | inl fi =>
      rcases fi with ⟨f,i⟩
      fin_cases i <;> simp [sourceForce,forestVector,forestNormal,Complex.real_smul,mul_assoc]
    | inr f =>
      fin_cases f <;> simp [sourceForce,Complex.real_smul]
  simp only [forceAtLabel,h,Finset.sum_mul]

noncomputable def prefixForce (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ) (mask : ℕ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun i : Fin 25 => mask.testBit i.val), forceAtLabel z l q n w split j

def sumBoxes : List ComplexInterval → ComplexInterval
  | [] => ComplexInterval.ofReal (GridInterval.point 0)
  | g::gs => g.add (sumBoxes gs)

theorem sumBoxes_sound {boxes : List ComplexInterval} {value : List ℂ}
    (hc : List.Forall₂ ComplexInterval.Contains boxes value) :
    (sumBoxes boxes).Contains value.sum := by
  induction hc with
  | nil => exact ComplexInterval.ofReal_sound (by simpa only [Rat.cast_zero] using GridInterval.point_sound 0)
  | cons hi _ ih => exact ComplexInterval.add_sound hi ih

def maskLabels (mask : ℕ) : List (Fin 25) :=
  (List.finRange 25).filter (fun i => mask.testBit i.val)

def cutBox (boxes : Fin 25 → ComplexInterval) (mask : ℕ) : ComplexInterval :=
  sumBoxes ((maskLabels mask).map boxes)

def certifiedCut (boxes : Fin 25 → ComplexInterval) (mask : ℕ) : Bool :=
  ZonotopeCheck.check (cutBox boxes mask) [] GridInterval.scale

theorem list_signed_sum {ι : Type*} [DecidableEq ι] (xs : List ι) (v : ι → ℂ)
    (hn : xs.Nodup) : (xs.map v).sum = ∑ i ∈ xs.toFinset, v i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert]
    · rw [ih hn.2]
    · simpa only [List.mem_toFinset] using hn.1

theorem certifiedCut_sound (z l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1)
    (w : Fin 10 → ℝ) (split : ℝ) (boxes : Fin 25 → ComplexInterval)
    (h : ∀ i, (boxes i).Contains (forceAtLabel z l q 1 w split i))
    {mask : ℕ} (hc : certifiedCut boxes mask = true) :
    ‖prefixForce z l q n w split mask‖ ≤ 1 := by
  have hrel (xs : List (Fin 25)) : List.Forall₂ ComplexInterval.Contains (xs.map boxes)
      (xs.map (forceAtLabel z l q 1 w split)) := by
    induction xs with
    | nil => exact .nil
    | cons j xs ih => exact .cons (h j) ih
  have hsum := sumBoxes_sound (hrel (maskLabels mask))
  have hs : (maskLabels mask).toFinset = Finset.univ.filter (fun i : Fin 25 => mask.testBit i.val) := by
    ext i
    simp [maskLabels]
  have hnd : (maskLabels mask).Nodup := (List.nodup_finRange _).filter _
  rw [list_signed_sum _ _ hnd,hs] at hsum
  change (cutBox boxes mask).Contains (prefixForce z l q 1 w split mask) at hsum
  have hi := ZonotopeCheck.sound_of_forall₂ (values := []) hsum List.Forall₂.nil hc
  simp only [List.map_nil,List.sum_nil,add_zero,div_self (GridInterval.grid_positive.ne')] at hi
  simp only [prefixForce,forceAtLabel_in_frame z l q n w split,←Finset.sum_mul,norm_mul,hn,mul_one]
  exact hi

end Bellman.SO2.S27
