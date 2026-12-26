import Bellman.RightPilot.Arc25.Gap

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def kap (z : ℝ) := kappa (t z) (u (r z)) (u (s z))
def et (z : ℝ) := eta (direction (P z))
def nv (z : ℝ) := nu (legB z) (direction (P z))

/-- Six fixed loads in cyclic order T, q, J, r, U, F.
T and F split the common positive real source. -/
def atoms (z : ℝ) : Fin 6 → ℂ :=
  ![(kap z : ℂ), -(lam z : ℂ)*vq (legA z) (legB z),
    -(nv z : ℂ)*j (legA z) (legB z), -(lam z : ℂ)*qa (legA z) (legB z),
    ⟨0,legB z*nv z⟩, (et z : ℂ)]

theorem split_weight (z : ℝ) : kap z + et z = lam z + legA z * nv z := by
  unfold lam weight kap et nv
  ring

theorem atoms_balance {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : ∑ i, atoms z i = 0 := by
  apply Complex.ext <;> simp [Fin.sum_univ_succ,atoms,vq,qa,j,Complex.mul_re,Complex.mul_im]
  · linear_combination split_weight z - lam z * (legs_sq hz.1 hz.2)
  · ring

def atomicA (z : ℝ) (x : Fin 6 → ℂ) :=
  min (x 0).re (x 5).re - dot (vq (legA z) (legB z)) (x 1) - dot (qa (legA z) (legB z)) (x 3)

def atomicB (z : ℝ) (x : Fin 6 → ℂ) :=
  legA z * min (x 0).re (x 5).re - dot (j (legA z) (legB z)) (x 2) + legB z * (x 4).im

/-- Both support-edge endpoints can be used without breaking ties.
The excess above the smaller projection occurs with nonnegative weights. -/
theorem atoms_work_of_signs {z : ℝ}
    (hk : 0 ≤ kap z) (hl : 0 ≤ lam z) (hn : 0 ≤ nv z) (he : 0 ≤ et z)
    (x : Fin 6 → ℂ) {m : ℝ} (ha : m ≤ atomicA z x) (hb : m ≤ atomicB z x) :
    (lam z + nv z)*m ≤ ∑ i, dot (atoms z i) (x i) := by
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ lam z from hl)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ nv z from hn)
  have hx := mul_le_mul_of_nonneg_left (min_le_left (x 0).re (x 5).re)
    (show 0 ≤ kap z from hk)
  have hy := mul_le_mul_of_nonneg_left (min_le_right (x 0).re (x 5).re)
    (show 0 ≤ et z from he)
  unfold atomicA at ha'
  unfold atomicB at hb'
  simp only [dot] at ha' hb'
  simp [Fin.sum_univ_succ,atoms,dot,Complex.mul_re,Complex.mul_im]
  linear_combination ha' + hb' + hx + hy - min (x 0).re (x 5).re * split_weight z

theorem atoms_work {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (x : Fin 6 → ℂ) {m : ℝ} (ha : m ≤ atomicA z x) (hb : m ≤ atomicB z x) :
    (lam z + nv z)*m ≤ ∑ i, dot (atoms z i) (x i) := by
  obtain ⟨⟨hk,_,hl,hn,he⟩,_⟩ := selected_profiles lo hi
  exact atoms_work_of_signs hk hl hn he x ha hb

end
end Bellman.RightPilot.Arc25.Gap
