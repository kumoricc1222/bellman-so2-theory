import Bellman.RightPilot.Arc25.Gap
import Bellman.RightPilot.Arc25.GapGeometry
import Bellman.RightPilot.Arc25.GapMasks
import Bellman.RightPilot.Arc25.AtomicProfile

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

theorem shared_bounds {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    Bounds z := by
  have hs : 0 ≤ s z := (selected_window lo hi).1
  obtain ⟨hr,ht,ht'⟩ := shared_angle_bounds lo hi
  have hprof := (selected_profiles lo hi).2
  constructor
  · rintro _ ⟨δ,hd,rfl|rfl⟩
    · exact ⟨(hprof δ hd).2,(xProfile_chord hs hd.1 hd.2 hr ht ht').trans (by norm_num)⟩
    · exact ⟨by simp [u],(u_short_chord hs hd.1 hd.2 hr).trans (by norm_num)⟩
  · rintro _ (rfl|⟨δ,hd,rfl⟩)
    · exact ⟨atomic_eta_bound _,shared_direction_chord lo hi⟩
    · exact ⟨(hprof δ hd).1,(qProfile_chord hs hd.1 hd.2 hr ht ht').trans (by norm_num)⟩
  · exact atomic_selected_bound lo hi
  · exact atomic_direction_bound _

theorem compatible_of_mask {i j : Fin 23} (hij : i ≤ j) (h : AllowedPair i j) :
    Compatible i j := by
  have ha := (allowedPair_iff i j hij).mp h
  unfold Compatible
  omega

/-- Every pair selected by the 57 historical prefix masks or the empty
mask has a unit chord bound, including independent cuts in one window. -/
theorem shared_chord {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {i j : Fin 23} {v w : ℂ} (hij : i ≤ j) (h : AllowedPair i j)
    (hv : Encloses z i v) (hw : Encloses z j w) : ‖w-v‖ ≤ 1 :=
  (shared_bounds lo hi).chord (compatible_of_mask hij h) hv hw

/-- Either orientation of a cut and bounded numerical perturbations of
its two endpoints. -/
theorem shared_cut {z ε : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {i j : Fin 23} {v w F : ℂ} (hij : i ≤ j) (h : AllowedPair i j)
    (hv : Encloses z i v) (hw : Encloses z j w)
    (he : ‖F-(w-v)‖ ≤ ε ∨ ‖F-(v-w)‖ ≤ ε) : ‖F‖ ≤ 1+ε := by
  have hb := shared_chord lo hi hij h hv hw
  have aux (x : ℂ) (hx : ‖x‖ ≤ 1) (he' : ‖F-x‖ ≤ ε) : ‖F‖ ≤ 1+ε := by
    have e := (norm_add_le (F-x) x).trans (add_le_add he' hx)
    rwa [sub_add_cancel,add_comm ε] at e
  rcases he with he|he
  · exact aux _ hb he
  · exact aux (v-w) (by rwa [norm_sub_rev]) he

end Bellman.RightPilot.Arc25.Gap
