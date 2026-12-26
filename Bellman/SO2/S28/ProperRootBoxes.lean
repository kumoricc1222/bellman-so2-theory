import Bellman.SO2.S28.ProperData
import Bellman.SO2.S28.ScalarCertificate
import Bellman.SO2.CisInterval

/-! Every angle enclosure used by the proper-tail proof is checked from the
defining root equation. The proposed rational endpoints carry no trust. -/

namespace Bellman.SO2.S28

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

def ProperRow.box (row : ProperRow) : RationalInterval :=
  ⟨(row.zlo : ℚ)/1000000, (row.zhi : ℚ)/1000000⟩

def ProperRow.rootBox (row : ProperRow) : RationalInterval :=
  ⟨((row.slo : ℚ)-100000)/1000000000000, ((row.shi : ℚ)+100000)/1000000000000⟩

def ProperRow.pBox (row : ProperRow) : RationalInterval :=
  ⟨((row.plo : ℚ)-1000000)/1000000000000, ((row.phi : ℚ)+1000000)/1000000000000⟩

def ProperRow.qBox (row : ProperRow) : RationalInterval :=
  ⟨((row.qlo : ℚ)-1000000)/1000000000000, ((row.qhi : ℚ)+1000000)/1000000000000⟩

def ProperRow.scalarCheck (r : ProperRow) : Bool :=
  let sl := RationalInterval.point r.rootBox.lo
  let sh := RationalInterval.point r.rootBox.hi
  decide (100000 ≤ r.slo) && B.gridLo r.box sl r.rootBox.lo && res.gridLo r.box sl 0 &&
    res.gridHi r.box sh 0

def pSine : Expression := 0-S

def angleCheck (I : RationalInterval) (e : Expression) (Z S : RationalInterval) : Bool :=
  decide (|I.lo| ≤ 1 ∧ |I.hi| ≤ 1) &&
    e.gridLo Z S (sinInterval I.lo).rational.hi &&
    e.gridHi Z S (sinInterval I.hi).rational.lo

def ProperRow.angleChecks (r : ProperRow) : Bool :=
  angleCheck r.pBox pSine r.box r.rootBox && angleCheck r.qBox Sq r.box r.rootBox

private def consecutive : ℕ → ℕ → List ProperRow → Bool
  | lo, hi, [] => decide (lo = hi)
  | lo, hi, r :: rs => decide (lo = r.zlo ∧ lo ≤ r.zhi) && consecutive r.zhi hi rs

private theorem consecutive_sound {z : ℝ} {lo hi : ℕ} {rs : List ProperRow}
    (hc : consecutive lo hi rs = true)
    (hlo : (lo : ℝ)/1000000 ≤ z) (hhi : z ≤ (hi : ℝ)/1000000)
    (hlt : lo < hi) :
    ∃ r ∈ rs, r.box.Contains z := by
  induction rs generalizing lo with
  | nil => have h : lo = hi := of_decide_eq_true hc; omega
  | cons r rs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨he,hr⟩ : lo = r.zlo ∧ lo ≤ r.zhi := of_decide_eq_true ha
    by_cases h : z ≤ (r.zhi : ℝ)/1000000
    · refine ⟨r,List.mem_cons_self,?_⟩
      simp only [ProperRow.box,RationalInterval.Contains,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
      simpa only [he] using And.intro hlo h
    · have hlt' : r.zhi < hi := by
        by_contra! hbad
        have hcast : (hi : ℝ) ≤ r.zhi := by exact_mod_cast hbad
        linarith only [hhi,hcast,lt_of_not_ge h]
      obtain ⟨s,hs,hc⟩ := ih hb (lt_of_not_ge h).le hlt'
      exact ⟨s,List.mem_cons_of_mem _ hs,hc⟩

private theorem coverage : consecutive 310300 381300 properRows = true := by decide +kernel

private theorem branch_covered (z : Icc e27 S29.e28) :
    ∃ row ∈ properRows, row.box.Contains (z : ℝ) := by
  apply consecutive_sound coverage
  · have h := e27_mem_Ioo.1.le.trans z.2.1
    convert h using 1 <;> norm_num
  · have hh : S29.e28 ≤ (381300 : ℝ)/1000000 := by
      by_contra! h
      have hmono := S29.endpointPolynomial_strictMono.monotoneOn
        (show (381300 : ℝ)/1000000 ∈ Ici (3/8) by norm_num)
        (show S29.e28 ∈ Ici (3/8) from S29.e28_spec.1.1) h.le
      rw [S29.e28_spec.2] at hmono
      norm_num [S29.endpointPolynomial] at hmono
    exact z.2.2.trans hh
  · decide

private theorem res_eq (z s : ℝ) : res.value z s = scalarResidual z s := by
  simp [res, Expression.value, Z, S, A, B, Cp, Dq, scalarResidual, scalarX,
    pCos, qDen, legA, legB, pow_two]

theorem ProperRow.rootBox_sound (z : Icc e27 S29.e28) {row : ProperRow}
    (hz : row.box.Contains (z : ℝ)) (hc : row.scalarCheck = true) :
    row.rootBox.Contains (branchS z) := by
  have hb := e27_e28_subset_parameterBand z.2
  have hr := branchS_spec z
  have hs : branchS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hb).le.trans hr.1.1, hr.1.2⟩
  simp only [ProperRow.scalarCheck, Bool.and_eq_true_iff] at hc
  have hlo : (row.rootBox.lo : ℝ) ∈ Icc 0 (legB z) := by
    refine ⟨?_, ?_⟩
    · have hlo : 100000 ≤ row.slo := of_decide_eq_true hc.1.1.1
      unfold ProperRow.rootBox
      push_cast
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)) (by norm_num)
    · have h := lt_of_gridLo hz (RationalInterval.point_contains row.rootBox.lo) hc.1.1.2
      exact h.le
  have hhi : (0 : ℝ) ≤ row.rootBox.hi := by unfold ProperRow.rootBox; push_cast; positivity
  have hresLo := lt_of_gridLo hz (RationalInterval.point_contains row.rootBox.lo) hc.1.2
  have hresHi := lt_of_gridHi hz (RationalInterval.point_contains row.rootBox.hi) hc.2
  rw [res_eq,Rat.cast_zero] at hresLo hresHi
  constructor
  · by_contra! h
    have h' := scalar_strictAntiOn hb hs hlo h
    linarith only [h',hresLo,hr.2]
  · by_contra! h
    have h' := scalar_strictAntiOn hb (show (row.rootBox.hi : ℝ) ∈ Icc 0 (legB z) from
      ⟨hhi,h.le.trans hs.2⟩) hs h
    linarith only [h',hresHi,hr.2]

private theorem angleCheck_sound {I Z S : RationalInterval} {e : Expression}
    {z s θ : ℝ} (hZ : Z.Contains z) (hS : S.Contains s)
    (hθ : θ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (htrig : e.value z s = Real.sin θ)
    (hc : angleCheck I e Z S = true) : I.Contains θ := by
  simp only [angleCheck,Bool.and_eq_true_iff] at hc
  obtain ⟨hlo,hhi⟩ : |I.lo| ≤ 1 ∧ |I.hi| ≤ 1 := of_decide_eq_true hc.1.1
  have h1 := sinInterval_sound hlo
  have h2 := sinInterval_sound hhi
  have hs1 := h1.2.trans_lt (lt_of_gridLo hZ hS hc.1.2)
  have hs2 := (lt_of_gridHi hZ hS hc.2).trans_le h2.1
  rw [htrig] at hs1 hs2
  have mem (x : ℚ) (hx : |x| ≤ 1) : (x : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
    exact ⟨by linarith only [(abs_le.mp hx').1,Real.two_le_pi],
      by linarith only [(abs_le.mp hx').2,Real.two_le_pi]⟩
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt (mem _ hlo) hθ).mp hs1 |>.le,
    (Real.strictMonoOn_sin.lt_iff_lt hθ (mem _ hhi)).mp hs2 |>.le⟩

theorem ProperRow.angleBoxes_sound (z : Icc e27 S29.e28) {row : ProperRow}
    (hz : row.box.Contains (z : ℝ)) (hs : row.rootBox.Contains (branchS z))
    (hc : row.angleChecks = true) :
    row.pBox.Contains (branchAngles z).1 ∧ row.qBox.Contains (branchAngles z).2 := by
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hc
  have hb := e27_e28_subset_parameterBand z.2
  have hr := branchS_spec z
  have hs' : branchS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hb).le.trans hr.1.1, hr.1.2⟩
  change row.pBox.Contains (firstAngle (branchS z)) ∧
    row.qBox.Contains (secondAngle z (branchS z))
  constructor
  · apply angleCheck_sound hz hs ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩ _ hp
    calc
      _ = -(branchS z) := by simp [pSine,Expression.value,S]
      _ = _ := (sin_firstAngle hb hs').symm
  · apply angleCheck_sound hz hs ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩ _ hq
    calc
      _ = qSin z (branchS z) := by simp [Sq,Expression.value,S,Z,A,Dq,qSin,qDen,legA,pow_two]
      _ = _ := (sin_secondAngle hb hs').symm

private def rowVerified (r : ProperRow) : Bool := r.scalarCheck && r.angleChecks

section
set_option maxRecDepth 18000
set_option maxHeartbeats 0
private theorem verified0 : properRows0.all rowVerified = true := by decide +kernel
private theorem verified1 : properRows1.all rowVerified = true := by decide +kernel
private theorem verified2 : properRows2.all rowVerified = true := by decide +kernel
private theorem verified3 : properRows3.all rowVerified = true := by decide +kernel
private theorem verified4 : properRows4.all rowVerified = true := by decide +kernel
private theorem verified5 : properRows5.all rowVerified = true := by decide +kernel
private theorem verified6 : properRows6.all rowVerified = true := by decide +kernel
private theorem verified7 : properRows7.all rowVerified = true := by decide +kernel
private theorem verified8 : properRows8.all rowVerified = true := by decide +kernel
private theorem verified9 : properRows9.all rowVerified = true := by decide +kernel
private theorem verified10 : properRows10.all rowVerified = true := by decide +kernel
private theorem verified11 : properRows11.all rowVerified = true := by decide +kernel

private theorem verified : properRows.all rowVerified = true := by
  simp only [properRows,List.all_append,verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9, verified10, verified11,Bool.and_self]
end

theorem exists_checked_angle_box (z : Icc e27 S29.e28) :
    ∃ row ∈ properRows, row.box.Contains (z : ℝ) ∧ row.rootBox.Contains (branchS z) ∧
      row.pBox.Contains (branchAngles z).1 ∧ row.qBox.Contains (branchAngles z).2 := by
  obtain ⟨row,hm,hz⟩ := branch_covered z
  obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified _ hm)
  have hr := row.rootBox_sound z hz hs
  exact ⟨row,hm,hz,hr,row.angleBoxes_sound z hz hr ha⟩

end Bellman.SO2.S28
