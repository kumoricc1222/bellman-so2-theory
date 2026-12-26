import Bellman.RightPilot.Continue25.SweepValid

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Large
namespace Bellman.RightPilot.Continue25

structure Rect where
  Z : RationalInterval
  S : RationalInterval
  al : ℚ
  ah : ℚ
  bl : ℚ
  bh : ℚ
  w : Fin 5 → ℚ
  target : ℚ

def Rect.box (r : Rect) : Fin 5 → RationalInterval :=
  make r.Z.lo r.Z.hi r.al r.ah r.bl r.bh r.S.lo r.S.hi

def Rect.Good (r : Rect) : Prop :=
  (0 < r.Z.lo ∧ r.Z.hi < 1 ∧ 0 ≤ r.S.lo ∧ r.S.hi ≤ 1 ∧
    (0 ≤ r.al ∧ 0 ≤ r.ah ∧ r.al^2 ≤ 1-r.Z.hi ∧ 1-r.Z.lo ≤ r.ah^2) ∧
    (0 ≤ r.bl ∧ 0 ≤ r.bh ∧ r.bl^2 ≤ r.Z.lo ∧ r.Z.hi ≤ r.bh^2)) ∧
  ((∀ i, 0 ≤ r.w i) ∧ r.target ≤ r.w 0 + r.w 1 + r.w 2 ∧
    r.w 3 ≤ r.w 0 + r.al * r.w 2 ∧ r.w 4 ≤ r.al * r.w 1) ∧
  (∀ m ∈ canonical39Masks, squareBound r.box r.w m ≤ 1)

instance (r : Rect) : Decidable r.Good := by unfold Rect.Good; infer_instance

theorem Rect.sound (r : Rect) (hr : r.Good) {z σ M : ℝ}
    (hz : r.Z.Contains z) (hs : r.S.Contains σ) (hm : M ≤ (r.target : ℝ)) :
    ValidFor z σ M (fun i => (r.w i : ℝ)) := by
  obtain ⟨⟨zl,zu,sl,su,ha,hb⟩,⟨hw,ht,h1,h2⟩,hn⟩ := hr
  have hz' : z ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by exact_mod_cast zl) hz.1,
      lt_of_le_of_lt hz.2 (by exact_mod_cast zu)⟩
  have hb' := make_sound hz hs sl su ha hb
  have h : (r.target : ℝ) ≤ (r.w 0 : ℝ) + r.w 1 + r.w 2 := by exact_mod_cast ht
  apply valid_of_bounds hz' r.w r.al (hb' 1).1 hw (hm.trans h) h1 h2
  intro m hm'
  exact norm_bound z σ r.box hb' r.w m 1 (hn m hm') le_rfl

end Bellman.RightPilot.Continue25
