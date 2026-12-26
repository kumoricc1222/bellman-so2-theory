import Bellman.RightPilot.Arc25.SharedProfiles

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

private theorem direction_norm_le (P : ℂ) : ‖direction P‖ ≤ 1 := by
  by_cases h : ‖P‖ = 0
  · simp [direction, h]
  · simp [direction, norm_smul, h]

theorem atomic_direction_bound (P : ℂ) : ‖direction P‖ ≤ 1 := direction_norm_le P

theorem atomic_eta_bound (P : ℂ) : ‖(⟨-eta (direction P), 0⟩ : ℂ)‖ ≤ 1 := by
  have h := (Complex.abs_re_le_norm (direction P)).trans (direction_norm_le P)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [eta, neg_neg, zero_mul, add_zero]
  nlinarith only [(abs_le.mp h).1, (abs_le.mp h).2]

/-- The scalar condition for the isolated atom at gap 9. -/
theorem atomic_norm_bound {a b r l : ℝ} (hab : a^2+b^2=1)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (h : l*b ≤ 2*(b*Real.cos r-a*Real.sin r)) :
    ‖u r - (l:ℂ)*vq a b‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, vq,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  have ht := mul_nonneg (mul_nonneg hl hb) (sub_nonneg.mpr h)
  have hh := Real.sin_sq_add_cos_sq r
  have hh' := congrArg (fun x : ℝ => (l*b)^2*x) hab
  change (l*b)^2*(a^2+b^2) = (l*b)^2*1 at hh'
  nlinarith only [ht, hh, hh']

def atomicCheck (c : Cell) : Bool :=
  let g := ProfileInputs.ofCell c
  let d := (g.b.mul g.cr).sub (g.a.mul g.sr)
  decide ((g.lam.mul g.b).hi ≤ (d.add d).lo)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem atomic138 : atomicCheck Atlas.cell138 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem atomic139 : atomicCheck Atlas.cell139 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem atomic140 : atomicCheck Atlas.cell140 = true := by decide +kernel

private theorem lam_mem {g : ProfileInputs} {a b p q cs ss : ℝ}
    (ha : g.a.Contains a) (hb : g.b.Contains b) (hp : g.p.Contains p)
    (hq : g.q.Contains q) {cr sr : ℝ} (_hc : g.cr.Contains cr) (hs : g.sr.Contains sr)
    (he : g.cs.Contains cs) (hf : g.ss.Contains ss) (hg : g.check = true) :
    g.lam.Contains (cs + (b*a⁻¹)*(ss-sr) + (-(p*(Real.sqrt (p*p+q*q))⁻¹)) -
      a * (-(q*(Real.sqrt (p*p+q*q))⁻¹)*b⁻¹)) := by
  simp only [ProfileInputs.check, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hroot,hl,hA,hB,_,_,_,_,_,_,_,_⟩ := hg
  have hlen := GridInterval.sqrt_sound (GridInterval.add_sound
    (GridInterval.mul_sound hp hp) (GridInterval.mul_sound hq hq)) hroot
  have hx := GridInterval.mul_sound hp (GridInterval.inv_sound hlen hl)
  have hy := GridInterval.mul_sound hq (GridInterval.inv_sound hlen hl)
  have ht := GridInterval.mul_sound hb (GridInterval.inv_sound ha hA)
  have hz : (GridInterval.point 0).Contains (0:ℝ) := by
    simpa only [Rat.cast_zero] using GridInterval.point_sound 0
  have hk := GridInterval.add_sound he (GridInterval.mul_sound ht (GridInterval.sub_sound hf hs))
  have hv := GridInterval.mul_sound (GridInterval.sub_sound hz hy) (GridInterval.inv_sound hb hB)
  have hm := GridInterval.sub_sound (GridInterval.add_sound hk (GridInterval.sub_sound hz hx))
    (GridInterval.mul_sound ha hv)
  simpa only [ProfileInputs.lam, ProfileInputs.kap, ProfileInputs.t, ProfileInputs.et,
    ProfileInputs.nv, ProfileInputs.dy, ProfileInputs.dx, ProfileInputs.lengthP,
    ProfileInputs.lengthSq, zero_sub] using hm

private theorem cell_atomic {c : Cell} {z p q r : ℝ} (h : c.Contains z p q r)
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : (ProfileInputs.ofCell c).check = true) (ha : atomicCheck c = true) :
    ‖u r - ((weight (legA z) (legB z) (legB z / legA z) (direction (pointP p q))
      (u r) (u (endAngle z r)) : ℝ) : ℂ) * vq (legA z) (legB z)‖ ≤ 1 := by
  obtain ⟨hZ,hP,hQ,hR⟩ := h
  have h1 : GeoBox.one.Contains (1:ℝ) := by
    simpa only [GeoBox.one, Rat.cast_one] using GridInterval.point_sound 1
  have hg' := hg
  simp only [GeoBox.geometryCheck, Bool.and_eq_true, decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨⟨hl,hh,ha0,hbg,hden⟩,haa⟩,hbb⟩,hhs⟩ := hg'
  have hA : (GeoBox.aa c.Z).Contains (legA z) := GridInterval.sqrt_sound (GridInterval.sub_sound h1 hZ) haa
  have hB : (GeoBox.bb c.Z).Contains (legB z) := GridInterval.sqrt_sound hZ hbb
  obtain ⟨hcr,hsr⟩ := GeoBox.trig_sound hR hl hh
  have hH : (GeoBox.hh c.Z c.R).Contains (height z r) := by
    simpa only [GeoBox.hh, height, pow_two] using
      (GridInterval.sqrt_sound (GridInterval.sub_sound h1
        (GridInterval.mul_sound hZ (GridInterval.mul_sound hcr hcr))) hhs)
  have hcs : (GeoBox.cc c.Z c.R).Contains (cosEnd z r) :=
    GridInterval.add_sound (GridInterval.mul_sound hA hH) (GridInterval.mul_sound hZ hcr)
  have hss : (GeoBox.ss c.Z c.R).Contains (sinEnd z r) :=
    GridInterval.sub_sound (GridInterval.mul_sound hB hH)
      (GridInterval.mul_sound (GridInterval.mul_sound hA hB) hcr)
  have hm := lam_mem (g := ProfileInputs.ofCell c) hA hB hP hQ hcr hsr hcs hss hk
  have he : weight (legA z) (legB z) (legB z / legA z) (direction (pointP p q))
      (u r) (u (endAngle z r)) =
      cosEnd z r + (legB z*(legA z)⁻¹)*(sinEnd z r-Real.sin r) +
      (-(p*(Real.sqrt (p*p+q*q))⁻¹)) - legA z *
      (-(q*(Real.sqrt (p*p+q*q))⁻¹)*(legB z)⁻¹) := by
    have hs := endAngle_spec hz hr
    simp only [weight, kappa, eta, nu, direction, pointP, Complex.norm_def,
      Complex.normSq_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, hs.1, hs.2.1,
      Complex.ofReal_re, Complex.neg_re, Complex.neg_im, div_eq_mul_inv]
    ring
  rw [← he] at hm
  have hv := ProfileInputs.cell_sound (c := c) ⟨hZ,hP,hQ,hR⟩ hz hr hg hk
  have hlw : 0 ≤ weight (legA z) (legB z) (legB z / legA z) (direction (pointP p q))
      (u r) (u (endAngle z r)) := hv.2.2.1
  have hd := GridInterval.sub_sound (GridInterval.mul_sound hB hcr) (GridInterval.mul_sound hA hsr)
  have hd' := GridInterval.add_sound hd hd
  have hl' := GridInterval.mul_sound hm hB
  simp only [atomicCheck, decide_eq_true_eq] at ha
  let d := (((ProfileInputs.ofCell c).b.mul (ProfileInputs.ofCell c).cr).sub
    ((ProfileInputs.ofCell c).a.mul (ProfileInputs.ofCell c).sr))
  change ((ProfileInputs.ofCell c).lam.mul (ProfileInputs.ofCell c).b).hi ≤ (d.add d).lo at ha
  have hc' : (↑(((ProfileInputs.ofCell c).lam.mul (ProfileInputs.ofCell c).b).hi) : ℝ) ≤
      ((d.add d).lo : ℝ) := by
    exact_mod_cast ha
  have hle := ((GridInterval.contains_iff.mp hl').2).trans
    ((div_le_div_of_nonneg_right hc' GridInterval.grid_positive.le).trans
      (GridInterval.contains_iff.mp hd').1)
  apply atomic_norm_bound (legs_sq hz.1.le (by linarith only [hz.2]))
    (legB_pos hz.1).le hlw
  simp only [ProfileInputs.ofCell] at hle
  linarith only [hle]

/-- The isolated atomic prefix at gap 9 lies in the unit disk along the
selected branch throughout the shared interval. -/
theorem atomic_selected_bound {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    let p := Atlas.selected z 0
    let q := Atlas.selected z 1
    let r := Atlas.selected z 2
    let a := legA z
    let b := legB z
    let l := weight a b (b/a) (direction (pointP p q)) (u r) (u (endAngle z r))
    ‖u r - (l:ℂ) * vq a b‖ ≤ 1 := by
  obtain ⟨c,hc,hz⟩ := shared_profile_cover lo hi
  have hm : c ∈ Atlas.cells := by
    rcases hc with h | h | h <;> subst c <;> simp [Atlas.cells]
  have hk : (ProfileInputs.ofCell c).check = true := by
    rcases hc with h | h | h <;> subst c
    · exact ProfileInputs.checked138
    · exact ProfileInputs.checked139
    · exact ProfileInputs.checked140
  have ha : atomicCheck c = true := by
    rcases hc with h | h | h <;> subst c
    · exact atomic138
    · exact atomic139
    · exact atomic140
  obtain ⟨hx,_⟩ := Atlas.selected_mem hm hz
  have hv := List.all_eq_true.mp Atlas.checked c hm
  simp only [Cell.check, Cell.basic, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hzr : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith, by linarith⟩
  have hrr : Atlas.selected z 2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨⟨⟨_,_,hl,hh⟩,_⟩,_⟩ := hv
    have l : (0:ℝ) ≤ c.R.rational.lo := by exact_mod_cast hl
    have u : (c.R.rational.hi:ℝ) ≤ 1 := by exact_mod_cast hh
    exact ⟨l.trans hx.2.2.2.1, hx.2.2.2.2.trans u⟩
  exact cell_atomic hx hzr hrr hv.1.2 hk ha

end
end Bellman.RightPilot.Arc25
