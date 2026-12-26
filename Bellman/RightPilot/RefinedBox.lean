import Bellman.RightPilot.RefinedMass
import Bellman.RightPilot.RefinedSolution
import Bellman.RightPilot.LargeBox

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined

/-- Input to a fixed-forest check. Each group may partition z independently. -/
structure Window where
  zl : ℚ
  zh : ℚ
  al : ℚ
  ah : ℚ
  bl : ℚ
  bh : ℚ

def Window.ok (r : Window) : Prop :=
  (0 ≤ r.al ∧ 0 ≤ r.ah ∧ r.al^2 ≤ 1-r.zh ∧ 1-r.zl ≤ r.ah^2) ∧
  (0 ≤ r.bl ∧ 0 ≤ r.bh ∧ r.bl^2 ≤ r.zl ∧ r.zh ≤ r.bh^2)

instance (r : Window) : Decidable r.ok := by unfold Window.ok; infer_instance

def Window.box (r : Window) : S27.ForestBoxes :=
  let a := GridInterval.round ⟨r.al,r.ah⟩
  let b := GridInterval.round ⟨r.bl,r.bh⟩
  let shift : ComplexInterval := ⟨cosInterval (7/100),sinInterval (7/100)⟩
  let axis : ComplexInterval := ⟨GridInterval.point 0,GridInterval.point (-1)⟩
  ⟨a,b,(shift.mul ⟨a,b.neg⟩).mul axis,q0Box⟩

def Window.limit (r : Window) : ℚ := 20966/10000 - 3*(872927/1000000-r.ah)

/-- Geometric enclosure independent of the mass target and phase. -/
theorem Window.geometry {r : Window} {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (h : r.ok) (hl : (r.zl:ℝ) ≤ z) (hu : z ≤ r.zh) :
    r.box.Contains z (parameter z) q0 ∧ legA z ≤ (r.ah:ℝ) := by
  have t := Large.make_sound (zl := r.zl) (zh := r.zh) (sl := 0) (sh := 0)
    (σ := 0) (z := z) ⟨hl,hu⟩ (by norm_num) le_rfl (by norm_num) h.1 h.2
  have ha : (⟨r.al,r.ah⟩ : RationalInterval).Contains (legA z) := t 1
  have hb : (⟨r.bl,r.bh⟩ : RationalInterval).Contains (legB z) := t 2
  have a := GridInterval.round_sound ha
  have b := GridInterval.round_sound hb
  refine ⟨⟨a,b,?_,q0Box_sound⟩,ha.2⟩
  · rw [parameter_eq,entry,sub_eq_add_neg,sub_eq_add_neg,cis_add,cis_add]
    apply ComplexInterval.mul_sound
    · apply ComplexInterval.mul_sound
      · have c := cosInterval_sound (x := 7/100) (by rw [abs_le]; norm_num)
        have s := sinInterval_sound (x := 7/100) (by rw [abs_le]; norm_num)
        push_cast at c s
        exact ⟨by rw [cis_re]; exact c,by rw [cis_im]; exact s⟩
      · exact ⟨by simpa only [cis_re, Real.cos_neg, S28.theta_cos hz] using a,
          by simpa only [cis_im, Real.sin_neg, S28.theta_sin hz] using GridInterval.neg_sound b⟩
    · exact ⟨by simpa using GridInterval.point_sound 0,
        by simpa using GridInterval.point_sound (-1)⟩

theorem Window.sound {r : Window} {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (h : r.ok) (hl : (r.zl:ℝ) ≤ z) (hu : z ≤ r.zh) :
    r.box.Contains z (parameter z) q0 ∧ s26Mass z ≤ (r.limit:ℝ) := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨hb,e⟩ := Window.geometry hz h hl hu
  refine ⟨hb,(mass_cap lo hi).1.trans ?_⟩
  unfold Window.limit cap
  push_cast
  linarith only [e]

def Pass (g : ℕ) (z : ℝ) : Prop :=
  ∃ (B : S27.ForestBoxes) (mU : ℚ) (gate : S27.Gate),
    B.Contains z (parameter z) q0 ∧ s26Mass z ≤ (mU:ℝ) ∧
    gate.alphabetCheck (alphabet g) = true ∧ gate.masks = masks g ∧ gate.check B mU = true

theorem pass {r : Window} {g : ℕ} {w : S27.Gate} {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (hl : (r.zl:ℝ) ≤ z) (hu : z ≤ r.zh) (h : r.ok)
    (ha : w.alphabetCheck (alphabet g) = true) (hm : w.masks = masks g)
    (hc : w.check r.box r.limit = true) : Pass g z := by
  obtain ⟨hb,hl'⟩ := Window.sound lo hi h hl hu
  exact ⟨_,_,_,hb,hl',ha,hm,hc⟩

end Bellman.RightPilot.Refined
