import Bellman.RightPilot.Arc24.NormalDisk
import Bellman.RightPilot.Arc24.OtherDisk
import Bellman.RightPilot.Arc24.PrefixEvent
import Bellman.RightPilot.Arc25.GapGeometry

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Tail
noncomputable section

def t (z : ℝ) := legB z / legA z
def lam (z : ℝ) := Frame.price z (Joined.χ z) (Joined.r z)
def afterQ (z : ℝ) := Prefix.force z (Joined.χ z) (Joined.r z)
def beforeF (z : ℝ) : ℂ := ⟨-eta (Frame.U (Joined.χ z)),0⟩

def firstWindow (z : ℝ) (v : ℂ) : Prop :=
  ∃ δ ∈ Icc (Joined.s z) (Joined.r z),
    v = xProfile (t z) (Joined.r z) (Joined.s z) δ ∨ v = u δ

def lastWindow (z : ℝ) (v : ℂ) : Prop :=
  v = beforeF z ∨ ∃ δ ∈ Icc (Joined.s z) (Joined.r z),
    v = NormalDisk.normal z (Joined.χ z) (Joined.r z) δ

structure Bounds (z : ℝ) : Prop where
  first : ∀ v, firstWindow z v → ‖v‖ ≤ 1 ∧ ‖v-u (Joined.s z)‖ ≤ 1/2
  last : ∀ v, lastWindow z v → ‖v‖ ≤ 1 ∧ ‖v-Frame.U (Joined.χ z)‖ ≤ 1/2
  post : ‖afterQ z‖ ≤ 1
  second : ‖Frame.V z (Joined.χ z) (Joined.r z)‖ ≤ 1

private theorem chi_range {z : ℝ} (hz : z ∈ Joined.interval) :
    Joined.χ z ∈ Icc (0:ℝ) (1/2) := by
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
    rw [Joined.χ, Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Left.spec hl).1) 0
    change Left.cell.P.Contains (Left.selected z 0) at hh
    have hh' := GridInterval.contains_iff.mp hh
    norm_num [Left.cell, GridInterval.scale] at hh'
    constructor <;> linarith only [hh'.1,hh'.2]
  · have hb : z ∈ Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Joined.χ, Joined.of_right hb]
    have hh := (Band.domain.mp (Band.spec hb).1).1
    constructor <;> linarith only [hh.1,hh.2]

private theorem beforeF_bounds {z : ℝ} (hz : z ∈ Joined.interval) :
    ‖beforeF z‖ ≤ 1 ∧ ‖beforeF z - Frame.U (Joined.χ z)‖ ≤ 1/2 := by
  have hc := chi_range hz
  let χ := Joined.χ z
  have hs : 0 ≤ Real.sin χ :=
    Real.sin_nonneg_of_mem_Icc ⟨hc.1, by linarith only [hc.2,Real.pi_gt_three]⟩
  have hs' : Real.sin χ ≤ 1/2 := (Real.sin_le hc.1).trans hc.2
  have he : beforeF z = (⟨-Real.cos χ,0⟩ : ℂ) := by
    simp [beforeF, eta, Frame.U, χ]
  have hd : beforeF z - Frame.U χ = (Real.sin χ : ℂ) * Complex.I := by
    rw [he]
    apply Complex.ext <;> simp [Frame.U, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin]
  constructor
  · rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    nlinarith only [Real.sin_sq_add_cos_sq χ, sq_nonneg (Real.sin χ)]
  · change ‖beforeF z - Frame.U χ‖ ≤ 1/2
    rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      Complex.norm_I, mul_one]
    exact hs'

theorem bounds {z : ℝ} (hz : z ∈ Joined.interval) (hlo : Prefix.event ≤ z) :
    Bounds z := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hr : Joined.r z ∈ Icc (0:ℝ) (1/4) := OtherDisk.selected_short hz
  have hr' : Joined.r z ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans (by norm_num)⟩
  have hs : 0 ≤ Joined.s z ∧ Joined.s z ≤ Joined.r z :=
    (endAngle_spec hz' hr').2.2
  have ht : 0 ≤ t z := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht' : t z ≤ 1 := by
    have ha := legA_pos (show z < 1 by linarith only [hz'.2])
    apply (div_le_one ha).mpr
    exact Real.sqrt_le_sqrt (by linarith only [hz'.2])
  constructor
  · intro v hv
    obtain ⟨δ,hd,hv|hv⟩ := hv
    · subst v
      refine ⟨OtherDisk.joined_x hz hd, ?_⟩
      have hh := u_chord_le δ (Joined.r z)
      have hh' : ‖u δ - u (Joined.r z)‖ ≤ 1/4 := hh.trans (by
        rw [abs_of_nonpos (sub_nonpos.mpr hd.2)]
        linarith only [hd.1,hs.1,hr.2])
      have he : xProfile (t z) (Joined.r z) (Joined.s z) δ - u (Joined.s z) =
          (t z:ℂ)*Complex.I*(u δ-u (Joined.r z)) := by
        unfold xProfile
        ring
      rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht,Complex.norm_I,mul_one]
      exact (mul_le_mul_of_nonneg_left hh' ht).trans (by linarith only [ht'])
    · subst v
      refine ⟨le_of_eq (OtherDisk.unit_u _), ?_⟩
      exact (u_chord_le _ _).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
        linarith only [hd.2,hs.1,hr.2])
  · intro v hv
    rcases hv with hv|⟨δ,hd,hv⟩
    · subst v
      exact beforeF_bounds hz
    · subst v
      refine ⟨NormalDisk.joined_bound hz hd, ?_⟩
      have hh : ‖u (Joined.r z) - u δ‖ ≤ 1/4 :=
        (u_chord_le _ _).trans (by
          rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]
          linarith only [hd.1,hs.1,hr.2])
      have he : NormalDisk.normal z (Joined.χ z) (Joined.r z) δ - Frame.U (Joined.χ z) =
          (1+(t z:ℂ)*Complex.I)*(u (Joined.r z)-u δ) := by
        unfold NormalDisk.normal turn t
        ring
      have hc : ‖(1+(t z:ℂ)*Complex.I : ℂ)‖ ≤ 2 := by
        calc
          _ ≤ ‖(1:ℂ)‖ + ‖(t z:ℂ)*Complex.I‖ := norm_add_le _ _
          _ ≤ 2 := by
            rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
              abs_of_nonneg ht,Complex.norm_I,mul_one]
            linarith only [ht']
      rw [he,norm_mul]
      exact (mul_le_mul hc hh (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · exact (Prefix.disk_iff hz).mpr hlo
  · exact le_of_eq (Joined.unit_directions hz).2.2

end
end Bellman.RightPilot.Arc24.Tail
