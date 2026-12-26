import Bellman.SO2.S27.MiddleLower

namespace Bellman.SO2.S27.BandAssembly
open Set S27.OrderCover

def ExactOn (a b : ℚ) : Prop :=
  ∀ z : Icc (1/4 : ℝ) S28.e27, (a:ℝ) ≤ z → (z:ℝ) ≤ b →
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2)

theorem join {a b c : ℚ} (left : ExactOn a b) (right : ExactOn b c) : ExactOn a c := by
  intro z hl hr
  by_cases hz : (z:ℝ) ≤ b
  · exact left z hl hz
  · exact right z (lt_of_not_ge hz).le hr

structure OrderedRow where
  row : TransferBox
  checked : row.check = true
  lengthBound : row.lengthCheck = true
  proper : properZonotopeCheck row false = true

def ZeroOn (a b : ℚ) : Prop := ∀ (x : ℝ), (a:ℝ) ≤ x → x ≤ b →
  ∃ (r : TransferBox) (count : ℕ), r.Z.Contains x ∧ r.check = true ∧ 0 < count ∧ zeroTransferCheck r count = true

theorem zeroJoin {a b c : ℚ} (left : ZeroOn a b) (right : ZeroOn b c) : ZeroOn a c := by
  intro z hl hr
  by_cases hz : z ≤ b
  · exact left z hl hz
  · exact right z (lt_of_not_ge hz).le hr

theorem zeroCell (r : TransferBox) (count : ℕ) (h : r.check = true) (hc : 0 < count)
    (hz : zeroTransferCheck r count = true) : ZeroOn r.Z.lo r.Z.hi :=
  fun _ hl hr => ⟨r,count,⟨hl,hr⟩,h,hc,hz⟩

def zeroCounts : List ℕ := [8,12,16,24,32,48,64]

theorem zeroOfSearch (r : TransferBox) (h : r.check = true)
    (hc : zeroCounts.any (fun n => decide (0 < n) && zeroTransferCheck r n) = true) :
    ZeroOn r.Z.lo r.Z.hi := by
  obtain ⟨n,_,hn⟩ := List.any_eq_true.mp hc
  obtain ⟨hp,hz⟩ := Bool.and_eq_true_iff.mp hn
  exact zeroCell r n h (of_decide_eq_true hp) hz

private theorem enclosing {I J : RationalInterval}
    (h : J.lo ≤ I.lo ∧ I.hi ≤ J.hi) {x : ℝ} (hl : (I.lo:ℝ) ≤ x) (hr : x ≤ I.hi) : J.Contains x :=
  ⟨(Rat.cast_le.mpr h.1).trans hl,hr.trans (Rat.cast_le.mpr h.2)⟩

theorem lowCell (r : OrderedRow) (E : LowGateRows.Row)
    (hinc : r.row.Z.lo ≤ E.data.Z.lo ∧ E.data.Z.hi ≤ r.row.Z.hi)
    (hlow : (1/4:ℚ) < E.data.Z.lo ∧ E.data.Z.hi ≤ 67/250) : ExactOn E.data.Z.lo E.data.Z.hi := by
  intro z hl hr
  have hleft : (1/4:ℝ) < z := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hlow.1
    push_cast at h
    exact h.trans_le hl
  have hhi : (z:ℝ) ≤ 67/250 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hlow.2
    push_cast at h
    exact hr.trans h
  rw [← length_candidate]
  exact exact_of_low_rows z hleft hhi E ⟨hl,hr⟩ (low_continuous_of_outer z hleft
    (orderedOuterBound_of_proper z (orderedProperBound_of_checked_row z hleft
      (enclosing hinc hl hr) r.checked r.proper)))

def commonNamesCheck (gates : List Gate) : Bool :=
  MiddleOrderCover.groups.all fun i => gates.any fun g =>
    g.alphabetCheck (FiniteGateFirstCell.alphabet i) && decide (g.masks = LowOrderCover.groupMasks i)

def commonCert (r : GateRow) (gates : List Gate) (hr : r.check gates = true)
    (hg : commonNamesCheck gates = true) : CommonCertificate where
  row := r
  gates := gates
  checked := hr
  group := by
    intro i hi
    obtain ⟨g,hm,hg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hg i hi)
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hg
    exact ⟨g,hm,ha,of_decide_eq_true hb⟩

theorem middleCell (r : OrderedRow) (late : Bool) (C : CommonCertificate) (E : RefinementCertificateFor late)
    (hSame : C.row.Z = E.row.Z)
    (hinc : r.row.Z.lo ≤ C.row.Z.lo ∧ C.row.Z.hi ≤ r.row.Z.hi)
    (hdis : (1/4:ℚ) < C.row.Z.lo ∧ C.row.Z.hi ≤ 1529/5000)
    (hzero : late = true → ZeroOn r.row.Z.lo r.row.Z.hi) : ExactOn C.row.Z.lo C.row.Z.hi := by
  intro z hl hr
  have hleft : (1/4:ℝ) < z := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hdis.1
    push_cast at h
    exact h.trans_le hl
  have hright : (z:ℝ) < S28.e27 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hdis.2
    push_cast at h
    linarith only [hr,h,S28.e27_mem_Ioo.1]
  have hp := enclosing hinc hl hr
  rw [← length_candidate]
  exact exact_of_refinement_certificates z hleft hright hp r.checked r.lengthBound r.proper C ⟨hl,hr⟩ late E
    (hSame ▸ (show C.row.Z.Contains (z:ℝ) from ⟨hl,hr⟩)) (fun h => hzero h z hp.1 hp.2)

end Bellman.SO2.S27.BandAssembly
