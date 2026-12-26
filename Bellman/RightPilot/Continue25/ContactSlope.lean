import Bellman.RightPilot.Continue25.TerminalBox
import Bellman.RightPilot.Continue25.MassData1

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.Contact
open Arc25 Arc25.Atlas Arc25.Comparison
noncomputable section

def defect (z p q r : ℝ) : ℝ :=
  let s := Real.sin r
  let U := tangent (legA z) (legB z) (Real.cos r) s (height z r)
  2*(p*U-q) + Real.sqrt (p*p+q*q)*s*(U*U+1)

def balance (z : ℝ) := defect z (selected z 0) (selected z 1) (selected z 2)

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

def raw : Formula :=
  let z := Formula.coord 0
  let p := Formula.coord 1
  let q := Formula.coord 2
  let r := Formula.coord 3
  let c := Formula.cos r
  let s := Formula.sin r
  let a := Formula.sqrt (.sub (.lit 1) z)
  let h := Formula.sqrt (.sub (.lit 1) (z*(c*c)))
  let U := Formula.sqrt z * Formula.inv a - s * Formula.inv (a*(a*c+h))
  Formula.lit 2*(p*U-q) + Formula.sqrt (p*p+q*q)*s*(U*U+Formula.lit 1)

/-- The linear combination changes only the off-root extension. -/
def correctedDefect : Formula :=
  raw - Formula.lit (11/100)*residual 0 + residual 1 + Formula.lit (34/25)*residual 2

theorem raw_eval (z p q r : ℝ) : raw.eval ![z,p,q,r] = defect z p q r := by
  simp [raw,Formula.eval,defect,tangent,legA,legB,height,pow_two]

theorem at_root {z p q r : ℝ} (h : system z ![p,q,r] = 0) :
    correctedDefect.eval ![z,p,q,r] = defect z p q r := by
  have hf (i : Fin 3) : scalarF z p q r i = 0 := congrFun h i
  simp only [correctedDefect, Formula.eval, residual_eval, hf, mul_zero, add_zero, sub_zero]
  exact raw_eval _ _ _ _

def falls (c : Cell) : Bool :=
  (speed c correctedDefect).any (fun j => decide (j.hi < 0))

private theorem root_data {c : Cell} (hc : c ∈ Atlas.cells)
    {z : ℝ} (hz : c.Z.Contains z) :
    selected z ∈ c.domain ∧ system z (selected z) = 0 := by
  obtain ⟨hm,hr⟩ := Atlas.selected_mem hc hz
  have hx := (Cell.domain_coords hz).mpr hm
  obtain ⟨hz',hr'⟩ := (checked_runs c hc).1.range hz hx
  exact ⟨hx,(scalar_iff hz' hr').mpr hr⟩

theorem decreases {c : Cell} {Q : Cell.Preconditioner} (hc : c ∈ cells)
    (hq : RootSlope.slopeCheck c Q = some true) (hf : falls c = true)
    {z w : ℝ} (hz : c.Z.Contains z) (hw : c.Z.Contains w) (h : z < w) :
    balance w < balance z := by
  obtain ⟨hx,hx'⟩ := root_data hc hz
  obtain ⟨hy,hy'⟩ := root_data hc hw
  have hp := sub_pos.mpr h
  have hv := RootSlope.same_cell hq hw hz hy hx hy' hx'
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  change |selected w 0-selected z 0| ≤ ((1:ℚ):ℝ)*|w-z| at h₀
  change |selected w 1-selected z 1| ≤ ((2:ℚ):ℝ)*|w-z| at h₁
  change |selected w 2-selected z 2| ≤ ((17/5:ℚ):ℝ)*|w-z| at h₂
  norm_num [abs_of_pos hp] at h₀ h₁ h₂
  have hez : system z ![selected z 0,selected z 1,selected z 2] = 0 := by
    simpa [system] using hx'
  have hew : system w ![selected w 0,selected w 1,selected w 2] = 0 := by
    simpa [system] using hy'
  cases hj : speed c correctedDefect with
  | none => simp [falls,hj] at hf
  | some j =>
    have hneg : j.hi < 0 := by simpa [falls,hj] using hf
    have hs := speed_sound h (selected_mem hc hz).1 (selected_mem hc hw).1 h₀ h₁ h₂ hj
    rw [at_root hew,at_root hez] at hs
    have hlt := (GridInterval.contains_iff.mp hs).2.trans_lt
      (div_neg_of_neg_of_pos (by exact_mod_cast hneg) GridInterval.grid_positive)
    have ht := (div_lt_iff₀ hp).mp hlt
    rw [zero_mul] at ht
    exact sub_neg.mp ht

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem falls90 : falls cell90 = true := by decide +kernel
theorem falls91 : falls cell91 = true := by decide +kernel

open private checks90 checks91 from Bellman.RightPilot.Continue25.MassData1 in
theorem balance_decreases :
    StrictAntiOn balance (Icc (213/1000:ℝ) (1707/8000)) := by
  let b : ℝ := 8521/40000
  have l {x : ℝ} (hl : 213/1000 ≤ x) (hr : x ≤ b) : cell90.Z.Contains x := by
    rw [GridInterval.contains_iff]
    norm_num [cell90,GridInterval.scale]
    unfold b at hr
    constructor <;> linarith only [hl,hr]
  have r {x : ℝ} (hl : b ≤ x) (hr : x ≤ 1707/8000) : cell91.Z.Contains x := by
    rw [GridInterval.contains_iff]
    norm_num [cell91,GridInterval.scale]
    unfold b at hl
    constructor <;> linarith only [hl,hr]
  have left {u v : ℝ} (hu : 213/1000 ≤ u) (hv : v ≤ b) (h : u < v) :
      balance v < balance u :=
    decreases (c := cell90) (by simp [cells]) checks90.1 falls90
      (l hu (h.le.trans hv)) (l (hu.trans h.le) hv) h
  have right {u v : ℝ} (hu : b ≤ u) (hv : v ≤ 1707/8000) (h : u < v) :
      balance v < balance u :=
    decreases (c := cell91) (by simp [cells]) checks91.1 falls91
      (r hu (h.le.trans hv)) (r (hu.trans h.le) hv) h
  intro z hz w hw h
  rcases le_or_gt w b with hw'|hw'
  · exact left hz.1 hw' h
  rcases le_or_gt b z with hz'|hz'
  · exact right hz' hw.2 h
  exact (right le_rfl hw.2 hw').trans (left hz.1 le_rfl hz')

end
end Bellman.RightPilot.Continue25.Contact
