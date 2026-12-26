import Bellman.RightPilot.Arc25.Window21
import Bellman.RightPilot.Arc25.Atoms
import Bellman.RightPilot.Arc25.AtomicProfile
import Bellman.RightPilot.Arc25.GapGeometry

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25 Arc25.Gap

def coverCheck (c : Cell) : Bool :=
  decide (c.Z.rational.hi < 221/1000) ||
    ((ProfileInputs.ofCell c).check && atomicCheck c &&
      decide (c.P.rational.hi ≤ -7/10 ∧ -(1/4:ℚ) ≤ c.Q.rational.lo ∧ c.Q.rational.hi ≤ 1/4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover_checked : Atlas.cells.all coverCheck = true := by
  decide +kernel

private theorem before_bound {p q : ℝ} (hp : 7/10 ≤ |p|) (hq : |q| ≤ 1/4) :
    ‖(⟨-eta (direction (pointP p q)),0⟩ : ℂ) - direction (pointP p q)‖ ≤ 1/2 := by
  have hn : 7/10 ≤ ‖pointP p q‖ := hp.trans (Complex.abs_re_le_norm (pointP p q))
  have hn0 : 0 < ‖pointP p q‖ := by linarith
  have hi : |(direction (pointP p q)).im| ≤ 1/2 := by
    simp only [direction,Complex.smul_im,smul_eq_mul,abs_mul,abs_inv,
      abs_of_nonneg (norm_nonneg _)]
    change ‖pointP p q‖⁻¹ * |q| ≤ 1/2
    apply (inv_mul_le_iff₀ hn0).2
    linarith
  have he : (⟨-eta (direction (pointP p q)),0⟩ : ℂ) - direction (pointP p q) =
      (-(direction (pointP p q)).im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [eta,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,Complex.norm_I,mul_one]
  exact hi

theorem continuation_disk {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (hpost : ‖afterQ z‖ ≤ 1) (hlast : ‖beforeF z - direction (P z)‖ ≤ 1/2)
    (hprof : ∀ δ ∈ Icc (s z) (r z),
      ‖qProfile (P z) (t z) (r z) δ‖ ≤ 1 ∧ ‖xProfile (t z) (r z) (s z) δ‖ ≤ 1) :
    Bounds z := by
  have ha : 0 < legA z := legA_pos (by linarith only [hi])
  have hb : 0 < legB z := legB_pos (by linarith only [lo])
  have ht : 0 ≤ t z := div_nonneg hb.le ha.le
  have hu : t z ≤ 1 := (div_le_iff₀ ha).mpr (by
    rw [one_mul]; exact Real.sqrt_le_sqrt (by linarith only [hi]))
  have hw := window21 lo hi
  have hr := (radius21 lo hi).2
  have hend (x : ℝ) (hx : x ∈ Icc (s z) (r z)) :
      ‖u x - u (r z)‖ ≤ 17/100 :=
    (u_chord_le x (r z)).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith only [hx.1,hw.1,hr])
  constructor
  · rintro _ ⟨δ,hd,rfl|rfl⟩
    · refine ⟨(hprof δ hd).2,?_⟩
      rw [xProfile,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg ht,Complex.norm_I,mul_one]
      exact (mul_le_mul hu (hend _ hd) (norm_nonneg _) zero_le_one).trans (by norm_num)
    · refine ⟨by simp [u],(u_chord_le δ (s z)).trans ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
      linarith only [hd.2,hw.1,hr]
  · rintro _ (rfl|⟨δ,hd,rfl⟩)
    · exact ⟨atomic_eta_bound _,hlast⟩
    refine ⟨(hprof δ hd).1,?_⟩
    have hc : ‖1+(t z:ℂ)*Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
        Complex.norm_I,mul_one]
      linarith only [hu]
    have hq : qProfile (P z) (t z) (r z) δ - direction (P z) =
        (1+(t z:ℂ)*Complex.I)*(u (r z)-u δ) := by unfold qProfile turn; ring
    rw [hq,norm_mul,norm_sub_rev (u (r z))]
    exact (mul_le_mul hc (hend _ hd) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · exact hpost
  · exact atomic_direction_bound _

open private cell_atomic from Bellman.RightPilot.Arc25.AtomicProfile in
theorem profiles221 {z : ℝ} (lo : 221/1000 ≤ z) (hi : z ≤ 119/500) :
    (0 ≤ kap z ∧ 0 ≤ lam z ∧ 0 ≤ nv z ∧ 0 ≤ et z) ∧ Bounds z := by
  have lo' : 21/100 ≤ z := by linarith only [lo]
  obtain ⟨⟨c,hc,hx⟩,_⟩ := Atlas.selected_spec (by linarith only [lo]) hi
  have chk := List.all_eq_true.mp cover_checked c hc
  simp only [coverCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at chk
  rcases chk with h | ⟨⟨hk,ha⟩,hp,hq,hq'⟩
  · have hu : (c.Z.rational.hi : ℝ) < ((221/1000:ℚ):ℝ) := by exact_mod_cast h
    push_cast at hu
    exfalso
    linarith only [hx.1.2,hu,lo]
  have hg := List.all_eq_true.mp Atlas.checked c hc
  simp only [Cell.check,Cell.basic,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hz : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [lo],by linarith only [hi]⟩
  have rr := radius21 lo' hi
  have hr : r z ∈ Icc (0:ℝ) 1 := by
    unfold gamma25 at rr
    constructor <;> linarith only [rr.1,rr.2]
  obtain ⟨⟨h1,_,h2,h3,h4⟩,hh⟩ := cell_profiles hx hz hr hg.1.2 hk
  refine ⟨⟨h1,h2,h3,h4⟩,continuation_disk lo' hi
    (cell_atomic hx hz hr hg.1.2 hk ha) ?_ hh⟩
  have hp' : (c.P.rational.hi:ℝ) ≤ ((-7/10:ℚ):ℝ) := by exact_mod_cast hp
  have hq0 : ((-(1/4):ℚ):ℝ) ≤ (c.Q.rational.lo:ℝ) := by exact_mod_cast hq
  have hq1 : (c.Q.rational.hi:ℝ) ≤ ((1/4:ℚ):ℝ) := by exact_mod_cast hq'
  push_cast at hp' hq0 hq1
  apply before_bound
  · rw [abs_of_nonpos (by linarith only [hx.2.1.2,hp'])]
    linarith only [hx.2.1.2,hp']
  · exact abs_le.mpr ⟨hq0.trans hx.2.2.1.1,hx.2.2.1.2.trans hq1⟩

end Bellman.RightPilot.Continue25
