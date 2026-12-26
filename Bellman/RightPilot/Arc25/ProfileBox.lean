import Bellman.RightPilot.Arc25.Profile
import Bellman.RightPilot.Arc25.Atlas

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section
open GridInterval

/-- For the initial profile the fixed part need not be real. -/
theorem signed_profile_bound {V : ℂ} {t l r δ : ℝ}
    (hv : 0 ≤ V.re) (hw : V.im ≤ 0) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hr : r ≤ Real.pi/2) (hd : l ≤ δ) (he : δ ≤ r)
    (h : ‖profile V ((t:ℂ)*Complex.I) r‖ ≤ 1) :
    ‖profile V ((t:ℂ)*Complex.I) δ‖ ≤ 1 := by
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ δ) hr he
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (hl.trans hd) (by linarith [Real.pi_pos] : r ≤ Real.pi) he
  have hs' := mul_le_mul_of_nonneg_left hs hv
  have hc' := mul_le_mul_of_nonpos_left hc hw
  have hh := mul_le_mul_of_nonneg_left (add_le_add hs' hc') ht
  have h' : ‖profile V ((t:ℂ)*Complex.I) r‖^2 ≤ 1 := by
    nlinarith [norm_nonneg (profile V ((t:ℂ)*Complex.I) r)]
  rw [profile_sq] at h'
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h'
  have hsq : ‖profile V ((t:ℂ)*Complex.I) δ‖^2 ≤ 1^2 := by
    rw [profile_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith only [hh,h']
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end
/-- Scalar interval inputs for the two cumulative profiles. -/
structure ProfileInputs where
  a : GridInterval
  b : GridInterval
  p : GridInterval
  q : GridInterval
  cr : GridInterval
  sr : GridInterval
  cs : GridInterval
  ss : GridInterval

namespace ProfileInputs
open Bellman.SO2.GridInterval
def lengthSq (g : ProfileInputs) := (g.p.mul g.p).add (g.q.mul g.q)
def lengthP (g : ProfileInputs) := g.lengthSq.sqrt
def dx (g : ProfileInputs) := g.p.mul g.lengthP.inv
def dy (g : ProfileInputs) := g.q.mul g.lengthP.inv
def t (g : ProfileInputs) := g.b.mul g.a.inv
def kap (g : ProfileInputs) := g.cs.add (g.t.mul (g.ss.sub g.sr))
def et (g : ProfileInputs) := (GridInterval.point 0).sub g.dx
def nv (g : ProfileInputs) := ((GridInterval.point 0).sub g.dy).mul g.b.inv
def lam (g : ProfileInputs) := (g.kap.add g.et).sub (g.a.mul g.nv)
def qx (g : ProfileInputs) := ((g.dx.add g.cr).sub g.cs).add (g.t.mul (g.sr.sub g.ss))
def qy (g : ProfileInputs) := ((g.dy.sub g.sr).add g.ss).add (g.t.mul (g.cr.sub g.cs))
def qsq (g : ProfileInputs) := (g.qx.mul g.qx).add (g.qy.mul g.qy)
def vx (g : ProfileInputs) := g.cs.sub (g.t.mul g.sr)
def vy (g : ProfileInputs) := (GridInterval.point 0).sub (g.ss.add (g.t.mul g.cr))

def check (g : ProfileInputs) : Bool :=
  g.lengthSq.sqrtCheck g.lengthP &&
  decide (0 < g.lengthP.lo ∧ 0 < g.a.lo ∧ 0 < g.b.lo ∧
    0 ≤ g.kap.lo ∧ 0 ≤ g.t.lo ∧ 0 ≤ g.lam.lo ∧ 0 ≤ g.nv.lo ∧ 0 ≤ g.et.lo ∧
    g.qsq.hi ≤ scale ∧ 0 ≤ g.vx.lo ∧ g.vy.hi ≤ 0)

private theorem nonneg {I : GridInterval} {x : ℝ} (h : I.Contains x)
    (hl : 0 ≤ I.lo) : 0 ≤ x :=
  (div_nonneg (by exact_mod_cast hl) grid_positive.le).trans (contains_iff.mp h).1

private theorem upper {I : GridInterval} {x : ℝ} (h : I.Contains x)
    (hh : I.hi ≤ scale) : x ≤ 1 := by
  apply (contains_iff.mp h).2.trans
  exact (div_le_one grid_positive).mpr (by exact_mod_cast hh)

private theorem nonpos {I : GridInterval} {x : ℝ} (h : I.Contains x)
    (hh : I.hi ≤ 0) : x ≤ 0 := by
  apply (contains_iff.mp h).2.trans
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) grid_positive.le

/-- Soundness for arbitrary real values enclosed by the input intervals. -/
theorem sound {g : ProfileInputs} {a b p q cr sr cs ss : ℝ}
    (ha : g.a.Contains a) (hb : g.b.Contains b)
    (hp : g.p.Contains p) (hq : g.q.Contains q)
    (hc : g.cr.Contains cr) (hs : g.sr.Contains sr)
    (he : g.cs.Contains cs) (hf : g.ss.Contains ss) (hg : g.check = true) :
    let d := Real.sqrt (p*p+q*q)
    let x := p*d⁻¹
    let y := q*d⁻¹
    let t := b*a⁻¹
    let k := cs+t*(ss-sr)
    let v := -y/b
    let e := -x
    let m := k+e-a*v
    let qx := x+cr-cs+t*(sr-ss)
    let qy := y-sr+ss+t*(cr-cs)
    0 ≤ k ∧ 0 ≤ t ∧ 0 ≤ m ∧ 0 ≤ v ∧ 0 ≤ e ∧
      qx*qx+qy*qy ≤ 1 ∧ 0 ≤ cs-t*sr ∧ - (ss+t*cr) ≤ 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hroot,hl,hA,hB,hk,ht,hm,hv,he',hq',hx',hy'⟩ := hg
  have hlen : g.lengthP.Contains (Real.sqrt (p*p+q*q)) :=
    sqrt_sound (add_sound (mul_sound hp hp) (mul_sound hq hq)) hroot
  have hlen' := inv_sound hlen hl
  have ha' := inv_sound ha hA
  have hb' := inv_sound hb hB
  have hz : (GridInterval.point 0).Contains (0:ℝ) := by
    simpa only [Rat.cast_zero] using point_sound 0
  have hx := mul_sound hp hlen'
  have hy := mul_sound hq hlen'
  have htt := mul_sound hb ha'
  have hkk := add_sound he (mul_sound htt (sub_sound hf hs))
  have hee := sub_sound hz hx
  have hvv := mul_sound (sub_sound hz hy) hb'
  have hmm := sub_sound (add_sound hkk hee) (mul_sound ha hvv)
  have hqx := add_sound (sub_sound (add_sound hx hc) he) (mul_sound htt (sub_sound hs hf))
  have hqy := add_sound (add_sound (sub_sound hy hs) hf) (mul_sound htt (sub_sound hc he))
  have hxx := sub_sound he (mul_sound htt hs)
  have hyy := sub_sound hz (add_sound hf (mul_sound htt hc))
  dsimp
  exact ⟨nonneg hkk hk, nonneg htt ht, by simpa only [zero_sub, div_eq_mul_inv] using nonneg hmm hm,
    by simpa only [zero_sub, neg_mul, div_eq_mul_inv] using nonneg hvv hv,
    by simpa only [zero_sub] using nonneg hee he',
    upper (add_sound (mul_sound hqx hqx) (mul_sound hqy hqy)) hq',
    nonneg hxx hx', by simpa only [zero_sub] using nonpos hyy hy'⟩

end ProfileInputs
namespace ProfileInputs

def ofCell (c : Cell) : ProfileInputs :=
  ⟨GeoBox.aa c.Z, GeoBox.bb c.Z, c.P, c.Q, GeoBox.crBox c.R, GeoBox.srBox c.R,
   GeoBox.cc c.Z c.R, GeoBox.ss c.Z c.R⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked138 : (ofCell Atlas.cell138).check = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked139 : (ofCell Atlas.cell139).check = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked140 : (ofCell Atlas.cell140).check = true := by decide +kernel

end ProfileInputs

end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25
open Set Bellman.SO2 Bellman.SO2.GridInterval
noncomputable section

/-- The profile checker encloses the actual endpoint coordinates. -/
theorem ProfileInputs.cell_sound {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : (ProfileInputs.ofCell c).check = true) :
    let d := Real.sqrt (p*p+q*q)
    let t := legB z / legA z
    let k := kappa t (u r) (u (endAngle z r))
    let v := nu (legB z) (direction (pointP p q))
    let e := eta (direction (pointP p q))
    0 ≤ k ∧ 0 ≤ t ∧ 0 ≤ k+e-legA z*v ∧ 0 ≤ v ∧ 0 ≤ e ∧
      (p*d⁻¹+Real.cos r-cosEnd z r+t*(Real.sin r-sinEnd z r))^2 +
      (q*d⁻¹-Real.sin r+sinEnd z r+t*(Real.cos r-cosEnd z r))^2 ≤ 1 ∧
      0 ≤ cosEnd z r-t*Real.sin r ∧ -(sinEnd z r+t*Real.cos r) ≤ 0 := by
  obtain ⟨hZ,hP,hQ,hR⟩ := h
  have h1 : GeoBox.one.Contains (1:ℝ) := by
    simpa only [GeoBox.one, Rat.cast_one] using point_sound 1
  simp only [GeoBox.geometryCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hl,hh,ha0,hbg,hden⟩,ha⟩,hb⟩,hhs⟩ := hg
  have hA : (GeoBox.aa c.Z).Contains (legA z) :=
    sqrt_sound (sub_sound h1 hZ) ha
  have hB : (GeoBox.bb c.Z).Contains (legB z) := sqrt_sound hZ hb
  obtain ⟨hcr,hsr⟩ := GeoBox.trig_sound hR hl hh
  have hH : (GeoBox.hh c.Z c.R).Contains (height z r) := by
    simpa only [GeoBox.hh, height, pow_two] using
      (sqrt_sound (sub_sound h1 (mul_sound hZ (mul_sound hcr hcr))) hhs)
  have hcs : (GeoBox.cc c.Z c.R).Contains (cosEnd z r) :=
    add_sound (mul_sound hA hH) (mul_sound hZ hcr)
  have hss : (GeoBox.ss c.Z c.R).Contains (sinEnd z r) :=
    sub_sound (mul_sound hB hH) (mul_sound (mul_sound hA hB) hcr)
  have v := ProfileInputs.sound (g := ProfileInputs.ofCell c) hA hB hP hQ hcr hsr hcs hss hk
  have ht := (endAngle_spec hz hr)
  simp only [kappa, nu, eta, direction, pointP, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.norm_def, Complex.normSq_apply, Complex.ofReal_re,
    u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, ht.1, ht.2.1,
    Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_comm, div_eq_mul_inv,
    pow_two] at v ⊢
  ring_nf at v ⊢
  exact v

end
end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25
noncomputable section

private theorem direction_le (P : ℂ) : ‖direction P‖ ≤ 1 := by
  by_cases h : ‖P‖ = 0
  · simp [direction, h]
  · simp [direction, norm_smul, h]

def qProfile (P : ℂ) (t r δ : ℝ) := direction P + turn t (u r-u δ)
def xProfile (t r s δ : ℝ) := u s + (t:ℂ)*Complex.I*(u δ-u r)

theorem qProfile_bound {P : ℂ} {t s r δ : ℝ}
    (hd : r-s < Real.pi) (hs : s ≤ δ) (hr : δ ≤ r)
    (hq : ‖qProfile P t r s‖ ≤ 1) : ‖qProfile P t r δ‖ ≤ 1 := by
  let V := direction P + turn t (u r)
  let W := -(1+(t:ℂ)*Complex.I)
  have eqn (x : ℝ) : profile V W x = qProfile P t r x := by
    unfold profile V W qProfile turn
    ring
  have ha : 1 ≤ ‖V‖^2 + ‖W‖^2 := by
    have := q_profile_constant t
    dsimp only [W]
    nlinarith only [this, sq_nonneg ‖V‖]
  rw [← eqn δ]
  apply profile_bound ha hd hs hr
  · rwa [eqn]
  · rw [eqn]
    simpa [qProfile, turn] using direction_le P

theorem xProfile_bound {t s r δ : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : r ≤ Real.pi/2) (h₁ : s ≤ δ) (h₂ : δ ≤ r)
    (hx : 0 ≤ (u s - (t:ℂ)*Complex.I*u r).re)
    (hy : (u s - (t:ℂ)*Complex.I*u r).im ≤ 0) :
    ‖xProfile t r s δ‖ ≤ 1 := by
  let V := u s - (t:ℂ)*Complex.I*u r
  have eqn (x : ℝ) : profile V ((t:ℂ)*Complex.I) x = xProfile t r s x := by
    unfold profile V xProfile
    ring
  have endp : ‖profile V ((t:ℂ)*Complex.I) r‖ ≤ 1 := by
    rw [eqn]
    simp [xProfile, u]
  rw [← eqn]
  exact signed_profile_bound hx hy ht hs hr h₁ h₂ endp

end
end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25
noncomputable section

theorem qProfile_sq (p q t r s : ℝ) :
    ‖qProfile (pointP p q) t r s‖^2 =
      (p*(Real.sqrt (p*p+q*q))⁻¹ + Real.cos r - Real.cos s + t*(Real.sin r-Real.sin s))^2 +
      (q*(Real.sqrt (p*p+q*q))⁻¹ - Real.sin r + Real.sin s + t*(Real.cos r-Real.cos s))^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [qProfile, direction, turn, pointP, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.norm_def, Complex.normSq_apply]
  ring

theorem cell_profiles {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : (ProfileInputs.ofCell c).check = true) :
    let t := legB z / legA z
    let s := endAngle z r
    let V := u s - (t:ℂ)*Complex.I*u r
    (0 ≤ kappa t (u r) (u s) ∧ 0 ≤ t ∧
      0 ≤ weight (legA z) (legB z) t (direction (pointP p q)) (u r) (u s) ∧
      0 ≤ nu (legB z) (direction (pointP p q)) ∧ 0 ≤ eta (direction (pointP p q))) ∧
    (∀ δ ∈ Icc s r, ‖qProfile (pointP p q) t r δ‖ ≤ 1 ∧ ‖xProfile t r s δ‖ ≤ 1) := by
  have v := ProfileInputs.cell_sound h hz hr hg hk
  dsimp only at v ⊢
  obtain ⟨hκ,ht,hm,hν,hη,hq,hx,hy⟩ := v
  have he := endAngle_spec hz hr
  have hq' : ‖qProfile (pointP p q) (legB z / legA z) r (endAngle z r)‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [qProfile_sq]
    simpa only [he.1, he.2.1, one_pow] using hq
  have hx' : 0 ≤ (u (endAngle z r) - ((legB z / legA z : ℝ):ℂ)*Complex.I*u r).re := by
    simpa [u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, Complex.mul_re,
      Complex.mul_im, he.1, he.2.1] using hx
  have hy' : (u (endAngle z r) - ((legB z / legA z : ℝ):ℂ)*Complex.I*u r).im ≤ 0 := by
    simp only [u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, he.1, he.2.1]
    linarith only [hy]
  refine ⟨⟨?_,ht,?_,?_,?_,⟩,?_⟩
  · simpa [kappa,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,he.1,he.2.1] using hκ
  · simpa [weight,kappa,eta,nu,direction,pointP,Complex.norm_def,Complex.normSq_apply,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,u,cis_re,cis_im,Real.cos_neg,
      Real.sin_neg,he.1,he.2.1,div_eq_mul_inv] using hm
  · simpa [nu,direction,pointP,Complex.norm_def,Complex.normSq_apply,
      Complex.smul_im,smul_eq_mul,div_eq_mul_inv] using hν
  · simpa [eta,direction,pointP,Complex.norm_def,Complex.normSq_apply,
      Complex.smul_re,smul_eq_mul] using hη
  · intro δ hδ
    refine ⟨qProfile_bound ?_ hδ.1 hδ.2 hq', xProfile_bound ht he.2.2.1 ?_ hδ.1 hδ.2 hx' hy'⟩
    · have := Real.pi_gt_three
      linarith only [hr.2,he.2.2.1,this]
    · have := Real.pi_gt_three
      linarith only [hr.2,this]

end
end Bellman.RightPilot.Arc25

namespace Bellman.RightPilot.Arc25

theorem shared_profile_cover {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    ∃ c : Cell, (c = Atlas.cell138 ∨ c = Atlas.cell139 ∨ c = Atlas.cell140) ∧ c.Z.Contains z := by
  rcases le_total z (237025/1000000) with h | h
  · refine ⟨Atlas.cell138, Or.inl rfl, ?_⟩
    norm_num [GridInterval.contains_iff, Atlas.cell138, GridInterval.scale]
    constructor <;> linarith only [lo, h]
  rcases le_total z (237525/1000000) with g | g
  · refine ⟨Atlas.cell139, Or.inr (Or.inl rfl), ?_⟩
    norm_num [GridInterval.contains_iff, Atlas.cell139, GridInterval.scale]
    constructor <;> linarith only [h, g]
  · refine ⟨Atlas.cell140, Or.inr (Or.inr rfl), ?_⟩
    norm_num [GridInterval.contains_iff, Atlas.cell140, GridInterval.scale]
    constructor <;> linarith only [g, hi]

end Bellman.RightPilot.Arc25
