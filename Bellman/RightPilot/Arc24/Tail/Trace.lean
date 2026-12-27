import Bellman.RightPilot.Arc24.Tail.Atoms
import Bellman.RightPilot.Arc25.Trace

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Tail
noncomputable section

def profile (z : ℝ) := windowProfile z (Frame.U (Joined.χ z)) (Joined.r z) (Joined.s z)

private theorem direction_U (χ : ℝ) : direction (Frame.U χ) = Frame.U χ := by
  simp [direction, Frame.unit_U]

/-- The six jumps match the consecutive cumulative profiles. -/
theorem trace_atoms {z : ℝ} (hz : z ∈ Joined.interval) :
    atoms z 0 = profile z 0 (Joined.s z) ∧
    atoms z 1 = afterQ z - profile z 1 (Joined.r z) ∧
    atoms z 2 = Frame.V z (Joined.χ z) (Joined.r z) - afterQ z ∧
    atoms z 3 = profile z 2 (Joined.s z) - Frame.V z (Joined.χ z) (Joined.r z) ∧
    atoms z 4 = beforeF z - profile z 2 (Joined.r z) ∧
    atoms z 5 = -beforeF z ∧
    profile z 0 (Joined.r z) = profile z 1 (Joined.s z) := by
  obtain ⟨hz',_⟩ := Joined.ranges hz
  have hr := (Joined.ranges hz).2
  have hd : (u (Joined.s z)).im = t z * ((u (Joined.r z)).re - (u (Joined.s z)).re) :=
    endpoint_equation hz' hr
  have hw : profile z 2 (Joined.s z) = Frame.W z (Joined.χ z) (Joined.r z) := by
    change qProfile (Frame.U (Joined.χ z)) (t z) (Joined.r z) (Joined.s z) = _
    simp only [qProfile,direction_U,Frame.W,t,Joined.s]
  have hu : profile z 2 (Joined.r z) = Frame.U (Joined.χ z) := by
    change qProfile (Frame.U (Joined.χ z)) (t z) (Joined.r z) (Joined.r z) = _
    rw [qProfile_end,direction_U]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (kap z : ℂ) = xProfile (t z) (Joined.r z) (Joined.s z) (Joined.s z)
    exact (xProfile_start hd).symm
  · change -(lam z : ℂ)*vq (legA z) (legB z) = afterQ z - u (Joined.r z)
    unfold afterQ Prefix.force lam Frame.price
    ring
  · change -(nv z : ℂ)*j (legA z) (legB z) = Frame.V z (Joined.χ z) (Joined.r z) - afterQ z
    simp only [Frame.V,afterQ,Prefix.force,nv,lam,Frame.price]
    ring
  · rw [hw]
    change -(lam z : ℂ)*qa (legA z) (legB z) =
      Frame.W z (Joined.χ z) (Joined.r z) - Frame.V z (Joined.χ z) (Joined.r z)
    simpa only [lam,neg_mul] using ((Frame.jumps (χ := Joined.χ z) hz' hr).1).symm
  · rw [hu]
    have hb := (legB_pos hz'.1).ne'
    change (⟨0,legB z*nv z⟩ : ℂ) = beforeF z - Frame.U (Joined.χ z)
    unfold beforeF nv nu eta Frame.U
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im] <;>
      field_simp <;> ring
  · change (et z : ℂ) = -beforeF z
    unfold et beforeF eta
    apply Complex.ext <;> simp
  · change xProfile (t z) (Joined.r z) (Joined.s z) (Joined.r z) = u (Joined.s z)
    exact xProfile_end _ _ _

end
end Bellman.RightPilot.Arc24.Tail
