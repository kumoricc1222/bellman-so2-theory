import Bellman.RightPilot.Continue25.ContactEquality

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25
noncomputable section

/-- At a zero-length inserted segment, its orientation comes from the
terminal force rather than a normalized zero displacement. -/
def inserted (z p q r : ℝ) :=
  direction (pointP p q) + turn (legB z / legA z) (u r-u (endAngle z r))

theorem force_jumps {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (root : Root z p q r) :
    let a := legA z
    let b := legB z
    let t := b/a
    let v1 := direction (pointP p q)
    let v2 := direction (pointB z p q - pointP p q)
    let ur := u r
    let us := u (endAngle z r)
    inserted z p q r - v2 = -((weight a b t v1 ur us : ℂ) * qa a b) ∧
      v2 - ur = -((weight a b t v1 ur us : ℂ) * vq a b) -
        (nu b v1 : ℂ) * j a b := by
  have hg : 0 < (legA z)^2-(legB z)^2 := by
    rw [legA_sq (by linarith only [hz.2] : z ≤ 1), legB_sq hz.1.le]
    linarith only [hz.2]
  obtain ⟨hp,hb⟩ := balance (legB_pos hz.1).ne'
    (legs_sq hz.1.le (by linarith only [hz.2])) hg
    (direction (pointP p q)) (direction (pointB z p q - pointP p q))
    (u r) (u (endAngle z r)) (endpoint_equation hz hr) root.gradient
  dsimp only
  constructor
  · unfold inserted
    unfold rp at hp
    linear_combination hp
  · unfold rb at hb
    linear_combination hb

theorem projections {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (root : Root z p q r) :
    Contacts z (pointP p q) (pointB z p q) (pointC z p q r) (pointD z p q r)
      (rad25 z) r (endAngle z r) :=
  coordinates_contacts hz hr root.contact

def incomingAngle (p q : ℝ) := Real.arccos (-p / Real.sqrt (p*p+q*q))

/-- The first two coordinates of the normalized source direction determine
an angle in the third quadrant when p < 0 and q ≤ 0. -/
theorem angle_parameter (p q : ℝ) (hp : p ≤ 0) (hq : q ≤ 0)
    (hl : 0 < Real.sqrt (p*p+q*q)) :
    let χ := incomingAngle p q
    χ ∈ Icc (0:ℝ) Real.pi ∧
      (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) = direction (pointP p q) := by
  let L := Real.sqrt (p*p+q*q)
  have hL : 0 < L := hl
  have hsq : L^2 = p*p+q*q := Real.sq_sqrt
    (by nlinarith [sq_nonneg p, sq_nonneg q])
  have hple : -p ≤ L := by nlinarith [sq_nonneg q]
  have hp0 : 0 ≤ -p / L := div_nonneg (neg_nonneg.mpr hp) hL.le
  have hq0 : 0 ≤ -q / L := div_nonneg (neg_nonneg.mpr hq) hL.le
  have hp1 : -p / L ≤ 1 := (div_le_one hL).mpr hple
  let χ := Real.arccos (-p/L)
  have hc : Real.cos χ = -p/L := Real.cos_arccos (by linarith) hp1
  have hs0 : 0 ≤ Real.sin χ := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hunit : (-p/L)^2 + (-q/L)^2 = 1 := by
    field_simp [hL.ne']
    nlinarith only [hsq]
  have hs : Real.sin χ = -q/L := by
    have hh := Real.sin_sq_add_cos_sq χ
    rw [hc] at hh
    apply (sq_eq_sq₀ hs0 hq0).mp
    nlinarith only [hh,hunit]
  have hn : ‖pointP p q‖ = L := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rfl
  refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  apply Complex.ext
  · change -Real.cos χ = (direction (pointP p q)).re
    simp only [direction, Complex.smul_re, smul_eq_mul]
    change -Real.cos χ = ‖pointP p q‖⁻¹ * p
    rw [hn, hc]
    ring
  · change -Real.sin χ = (direction (pointP p q)).im
    simp only [direction, Complex.smul_im, smul_eq_mul]
    change -Real.sin χ = ‖pointP p q‖⁻¹ * q
    rw [hn, hs]
    ring

private theorem scaled_direction (X : ℂ) : ‖X‖ • direction X = X := by
  by_cases h : X = 0
  · simp [h, direction]
  · have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [direction, smul_smul, hn]

/-- With Q=P the inserted segment has length h=0. The unit-vector and
contact equations are supplied separately by the terminal-force
identity, force_jumps and projections. -/
theorem collapsed_segments {z p q r : ℝ}
    (hP : pointP p q ≠ 0) (hB : pointB z p q - pointP p q ≠ 0) :
    ∃ v ell h : ℝ, 0 < v ∧ 0 < ell ∧ h = 0 ∧
      pointP p q = v • direction (pointP p q) ∧
      pointB z p q = (pointP p q + h • inserted z p q r) +
        ell • direction (pointB z p q - pointP p q) := by
  refine ⟨‖pointP p q‖, ‖pointB z p q - pointP p q‖, 0,
    norm_pos_iff.mpr hP, norm_pos_iff.mpr hB, rfl, ?_, ?_⟩
  · exact (scaled_direction _).symm
  · rw [zero_smul, add_zero, scaled_direction]
    abel

theorem unit_direction {v : ℂ} (h : v ≠ 0) : ‖direction v‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

end
end Bellman.RightPilot.Arc24
