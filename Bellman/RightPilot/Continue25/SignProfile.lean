import Bellman.RightPilot.Arc25.AtomicProfile

open Set Bellman.SO2 Bellman.SO2.GridInterval Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Continue25
noncomputable section

/-- Profile checks with the disk bound supplied by the caller. -/
def signBase (g : ProfileInputs) : Bool :=
  g.lengthSq.sqrtCheck g.lengthP &&
  decide (0 < g.lengthP.lo ∧ 0 < g.a.lo ∧ 0 < g.b.lo ∧
    0 ≤ g.kap.lo ∧ 0 ≤ g.t.lo ∧ 0 ≤ g.lam.lo ∧ 0 ≤ g.nv.lo ∧ 0 ≤ g.et.lo ∧
    0 ≤ g.vx.lo ∧ g.vy.hi ≤ 0)

def signCheck (c : Cell) : Bool := signBase (ProfileInputs.ofCell c) && atomicCheck c

private theorem signCheck_parts {c : Cell} (h : signCheck c = true) :
    signBase (ProfileInputs.ofCell c) = true ∧ atomicCheck c = true := by
  simpa only [signCheck, Bool.and_eq_true] using h

private theorem nonneg {I : GridInterval} {x : ℝ} (h : I.Contains x)
    (hl : 0 ≤ I.lo) : 0 ≤ x :=
  (div_nonneg (by exact_mod_cast hl) grid_positive.le).trans (contains_iff.mp h).1

private theorem nonpos {I : GridInterval} {x : ℝ} (h : I.Contains x)
    (hh : I.hi ≤ 0) : x ≤ 0 := by
  apply (contains_iff.mp h).2.trans
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) grid_positive.le

private theorem signSound {g : ProfileInputs} {a b p q cr sr cs ss : ℝ}
    (ha : g.a.Contains a) (hb : g.b.Contains b)
    (hp : g.p.Contains p) (hq : g.q.Contains q)
    (hc : g.cr.Contains cr) (hs : g.sr.Contains sr)
    (he : g.cs.Contains cs) (hf : g.ss.Contains ss)
    (hq' :
      let d := Real.sqrt (p*p+q*q)
      let t := b*a⁻¹
      (p*d⁻¹+cr-cs+t*(sr-ss))*(p*d⁻¹+cr-cs+t*(sr-ss)) +
      (q*d⁻¹-sr+ss+t*(cr-cs))*(q*d⁻¹-sr+ss+t*(cr-cs)) ≤ 1)
    (hg : signBase g = true) :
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
  simp only [signBase, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hroot,hl,hA,hB,hk,ht,hm,hv,he',hx',hy'⟩ := hg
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
    hq',
    nonneg hxx hx', by simpa only [zero_sub] using nonpos hyy hy'⟩


private theorem cell_sign {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : signCheck c = true)
    (hq : ‖qProfile (pointP p q) (legB z / legA z) r (endAngle z r)‖ ≤ 1) :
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
  have hs := endAngle_spec hz hr
  have hq' : (p*(Real.sqrt (p*p+q*q))⁻¹+Real.cos r-cosEnd z r+
      (legB z * (legA z)⁻¹)*(Real.sin r-sinEnd z r)) *
      (p*(Real.sqrt (p*p+q*q))⁻¹+Real.cos r-cosEnd z r+
      (legB z * (legA z)⁻¹)*(Real.sin r-sinEnd z r)) +
      (q*(Real.sqrt (p*p+q*q))⁻¹-Real.sin r+sinEnd z r+
      (legB z * (legA z)⁻¹)*(Real.cos r-cosEnd z r)) *
      (q*(Real.sqrt (p*p+q*q))⁻¹-Real.sin r+sinEnd z r+
      (legB z * (legA z)⁻¹)*(Real.cos r-cosEnd z r)) ≤ 1 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hq
    rw [qProfile_sq, hs.1, hs.2.1] at hh
    simp only [one_pow] at hh
    simpa only [div_eq_mul_inv, pow_two] using hh
  have v := signSound (g := ProfileInputs.ofCell c) hA hB hP hQ hcr hsr hcs hss
    hq' (signCheck_parts hk).1
  have ht := (endAngle_spec hz hr)
  simp only [kappa, nu, eta, direction, pointP, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.norm_def, Complex.normSq_apply, Complex.ofReal_re,
    u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, ht.1, ht.2.1,
    Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_comm, div_eq_mul_inv,
    pow_two] at v ⊢
  ring_nf at v ⊢
  exact v


private theorem lam_mem {g : ProfileInputs} {a b p q cs ss : ℝ}
    (ha : g.a.Contains a) (hb : g.b.Contains b) (hp : g.p.Contains p)
    (hq : g.q.Contains q) {cr sr : ℝ} (_hc : g.cr.Contains cr) (hs : g.sr.Contains sr)
    (he : g.cs.Contains cs) (hf : g.ss.Contains ss) (hg : signBase g = true) :
    g.lam.Contains (cs + (b*a⁻¹)*(ss-sr) + (-(p*(Real.sqrt (p*p+q*q))⁻¹)) -
      a * (-(q*(Real.sqrt (p*p+q*q))⁻¹)*b⁻¹)) := by
  simp only [signBase, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hroot,hl,hA,hB,_,_,_,_,_,_,_⟩ := hg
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
    (hk : signCheck c = true)
    (hq : ‖qProfile (pointP p q) (legB z / legA z) r (endAngle z r)‖ ≤ 1)
    (ha : atomicCheck c = true) :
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
  have hm := lam_mem (g := ProfileInputs.ofCell c) hA hB hP hQ hcr hsr hcs hss (signCheck_parts hk).1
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
  have hv := cell_sign (c := c) ⟨hZ,hP,hQ,hR⟩ hz hr hg hk hq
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



private theorem profiles_sign {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : signCheck c = true)
    (hq : ‖qProfile (pointP p q) (legB z / legA z) r (endAngle z r)‖ ≤ 1) :
    let t := legB z / legA z
    let s := endAngle z r
    let V := u s - (t:ℂ)*Complex.I*u r
    (0 ≤ kappa t (u r) (u s) ∧ 0 ≤ t ∧
      0 ≤ weight (legA z) (legB z) t (direction (pointP p q)) (u r) (u s) ∧
      0 ≤ nu (legB z) (direction (pointP p q)) ∧ 0 ≤ eta (direction (pointP p q))) ∧
    (∀ δ ∈ Icc s r, ‖qProfile (pointP p q) t r δ‖ ≤ 1 ∧ ‖xProfile t r s δ‖ ≤ 1) := by
  have v := cell_sign h hz hr hg hk hq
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
/-- The disk condition may be proved separately. The remaining signs and the
isolated atom follow from the interval checks. -/
theorem sign_profiles {c : Cell} {z p q r : ℝ}
    (h : c.Contains z p q r) (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : GeoBox.geometryCheck c.Z c.P c.Q c.R = true)
    (hk : signCheck c = true)
    (hq : ‖qProfile (pointP p q) (legB z / legA z) r (endAngle z r)‖ ≤ 1) :
    (‖u r - ((weight (legA z) (legB z) (legB z / legA z) (direction (pointP p q))
      (u r) (u (endAngle z r)) : ℝ) : ℂ) * vq (legA z) (legB z)‖ ≤ 1) ∧
    (let t := legB z / legA z
     let s := endAngle z r
     (0 ≤ kappa t (u r) (u s) ∧ 0 ≤ t ∧
       0 ≤ weight (legA z) (legB z) t (direction (pointP p q)) (u r) (u s) ∧
       0 ≤ nu (legB z) (direction (pointP p q)) ∧ 0 ≤ eta (direction (pointP p q))) ∧
     (∀ δ ∈ Icc s r, ‖qProfile (pointP p q) t r δ‖ ≤ 1 ∧ ‖xProfile t r s δ‖ ≤ 1)) := by
  exact ⟨cell_atomic h hz hr hg hk hq (signCheck_parts hk).2,
    profiles_sign h hz hr hg hk hq⟩

end Bellman.RightPilot.Continue25
