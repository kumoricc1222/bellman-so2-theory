import Bellman.RightPilot.Continue25.SweepAll
import Bellman.RightPilot.Continue25.SweepWeight

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Large
namespace Bellman.RightPilot.Continue25

theorem Rect.sound_sum (r : Rect) (hr : r.Good) {z σ M : ℝ}
    (hz : r.Z.Contains z) (hs : r.S.Contains σ) (hm : M ≤ (r.weightSum : ℝ)) :
    ValidFor z σ M (fun i => (r.w i : ℝ)) := by
  obtain ⟨⟨zl,zu,sl,su,ha,hb⟩,⟨hw,ht,h1,h2⟩,hn⟩ := hr
  have hz' : z ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by exact_mod_cast zl) hz.1,
      lt_of_le_of_lt hz.2 (by exact_mod_cast zu)⟩
  have hb' := make_sound hz hs sl su ha hb
  have h : M ≤ (r.w 0 : ℝ) + r.w 1 + r.w 2 := by
    simpa only [Rect.weightSum, Rat.cast_add] using hm
  apply valid_of_bounds hz' r.w r.al (hb' 1).1 hw h h1 h2
  intro m hm'
  exact norm_bound z σ r.box hb' r.w m 1 (hn m hm') le_rfl

theorem sweep_valid_sum {z σ M : ℝ} (za : 21/100 ≤ z) (zb : z ≤ 237/1000)
    (sa : 0 ≤ σ) (sb : σ ≤ 513/1000)
    (hm : ∀ i : Fin 90, (rows i).Z.Contains z → M ≤ ((rows i).weightSum : ℝ)) :
    ∃ i : Fin 90, ValidFor z σ M (fun j => ((rows i).w j : ℝ)) := by
  obtain ⟨i, hz, hs⟩ := cover za zb sa sb
  exact ⟨i, (rows i).sound_sum (all_good i) hz hs (hm i hz)⟩

end Bellman.RightPilot.Continue25
