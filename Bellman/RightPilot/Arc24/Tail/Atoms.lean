import Bellman.RightPilot.Arc24.Tail.Bounds
import Bellman.RightPilot.Arc24.Tail.Signs
import Bellman.RightPilot.Arc25.Atoms

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Tail
noncomputable section

def kap (z : ℝ) := kappa (t z) (u (Joined.r z)) (u (Joined.s z))
def et (z : ℝ) := eta (Frame.U (Joined.χ z))
def nv (z : ℝ) := nu (legB z) (Frame.U (Joined.χ z))

/-- The six fixed loads in cyclic order T, q, J, r, U, F. -/
def atoms (z : ℝ) : Fin 6 → ℂ :=
  ![(kap z : ℂ), -(lam z : ℂ)*vq (legA z) (legB z),
    -(nv z : ℂ)*j (legA z) (legB z), -(lam z : ℂ)*qa (legA z) (legB z),
    ⟨0,legB z*nv z⟩, (et z : ℂ)]

theorem split_weight (z : ℝ) : kap z + et z = lam z + legA z * nv z := by
  unfold kap et nv lam Frame.price weight t Joined.s
  ring

theorem atoms_balance {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : ∑ i, atoms z i = 0 := by
  apply Complex.ext <;> simp [Fin.sum_univ_succ,atoms,vq,qa,j,Complex.mul_re,Complex.mul_im]
  · linear_combination split_weight z - lam z * (legs_sq hz.1 hz.2)
  · ring

/-- Both endpoints of the support edge are allowed, including ties. -/
theorem atoms_work {z : ℝ} (hz : z ∈ Joined.interval)
    (x : Fin 6 → ℂ) {m : ℝ} (ha : m ≤ Gap.atomicA z x) (hb : m ≤ Gap.atomicB z x) :
    (lam z + nv z)*m ≤ ∑ i, dot (atoms z i) (x i) := by
  obtain ⟨hk,hl,hn,he⟩ := signs hz
  change 0 ≤ kap z at hk
  change 0 ≤ lam z at hl
  change 0 ≤ nv z at hn
  change 0 ≤ et z at he
  have ha' := mul_le_mul_of_nonneg_left ha hl
  have hb' := mul_le_mul_of_nonneg_left hb hn
  have hx := mul_le_mul_of_nonneg_left (min_le_left (x 0).re (x 5).re) hk
  have hy := mul_le_mul_of_nonneg_left (min_le_right (x 0).re (x 5).re) he
  unfold Gap.atomicA at ha'
  unfold Gap.atomicB at hb'
  simp only [dot] at ha' hb'
  simp [Fin.sum_univ_succ,atoms,dot,Complex.mul_re,Complex.mul_im]
  linear_combination ha' + hb' + hx + hy - min (x 0).re (x 5).re * split_weight z

end
end Bellman.RightPilot.Arc24.Tail
