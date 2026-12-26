import Bellman.SO2.S28.ProperMesh

namespace Bellman.SO2.S28

open Set

private theorem norm_axisA (z : ℝ) : ‖axisA z‖ = legA z := by
  have he : axisA z = (legA z : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [axisA,Complex.mul_re,Complex.mul_im]
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Real.sqrt_nonneg _

private theorem norm_axisB (z : ℝ) : ‖axisB z‖ = legB z := by
  have he : axisB z = (legB z : ℂ) := by
    apply Complex.ext <;> simp [axisB]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Real.sqrt_nonneg _

noncomputable def sideBase (z c Λ : ℝ) (initial : Bool) (mask : ℕ) : ℂ :=
  atomValueSum ((if initial then initialAtomValues z c Λ else terminalAtomValues z c Λ).map Prod.fst) mask

noncomputable def sideSlope (z c Λ : ℝ) (initial : Bool) (mask : ℕ) : ℂ :=
  atomValueSum ((if initial then initialAtomValues z c Λ else terminalAtomValues z c Λ).map Prod.snd) mask

private theorem atomValueSum_norm (xs : List ℂ) (m : ℕ) :
    ‖atomValueSum xs m‖ ≤ (xs.map norm).sum := by
  induction xs generalizing m with
  | nil => simp [atomValueSum]
  | cons x xs ih =>
    simp only [atomValueSum,List.map_cons,List.sum_cons]
    split
    · exact (ih _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · exact (norm_add_le _ _).trans (add_le_add_left (ih _) _)

private theorem sideSlope_norm_le {z : ℝ} (hz : z ∈ parameterBand)
    (c Λ : ℝ) (initial : Bool) (mask : ℕ) : ‖sideSlope z c Λ initial mask‖ ≤ 3 := by
  have hl := legs_bounds hz
  cases initial
  · apply (atomValueSum_norm ..).trans
    simp only [Bool.false_eq_true,if_false,terminalAtomValues,List.map_cons,Prod.snd,List.map_nil,List.sum_cons,List.sum_nil,
      norm_neg,norm_axisA,norm_axisB,norm_normalFrame hz,add_zero]
    linarith only [hl.2.1,hl.2.2.2]
  · apply (atomValueSum_norm ..).trans
    simp only [if_true,initialAtomValues,List.map_cons,Prod.snd,List.map_nil,List.sum_cons,List.sum_nil,
      norm_axisA,norm_axisB,add_zero]
    linarith only [hl.2.1,hl.2.2.2]

noncomputable def arcOn {k : ℕ} (p q : ℝ) (s : Finset (Fin (k+1))) (dir : ℂ) : ℂ :=
  ∑ i ∈ s, meshWeight p q k • (cis (meshMidpoint p q k i.val)*dir)

noncomputable def properMeshForce {k : ℕ} (z c Λ p q : ℝ) (initial : Bool) (mask : ℕ)
    (τ : ℝ) (sN sX sE : Finset (Fin (k+1))) : ℂ :=
  sideBase z c Λ initial mask + τ • sideSlope z c Λ initial mask +
    arcOn p q sN (-normalFrame z) + arcOn p q sX (-axisB z) + arcOn p q sE (axisA z)

theorem ProperRow.meshForce_le (r : ProperRow) (bs : ForceBoxes)
    {z c Λ p q : ℝ} (hz : z ∈ parameterBand) (h : bs.Contains z c Λ)
    (hr : r.midpointCheck = true) (hchecked : r.properForcesWith bs = true)
    (hpq : p < q) (hquad : q-p ≤ Real.pi/2)
    (hp : (r.pBox.lo : ℝ) ≤ p) (hq : q ≤ (r.qBox.hi : ℝ))
    (initial : Bool) (mask : ℕ) (hm : mask < if initial then 3 else 7)
    (τ : ℝ) (hτ : 0 ≤ τ) {k : ℕ} (sN sX sE : Finset (Fin (k+1)))
    (hτu : τ + (if initial then legA z*(∑ _ ∈ sE, meshWeight p q k) else 0) ≤ legA z*(q-p))
    (hFine : (q-p)/((k:ℝ)+1) ≤ 1/720000) :
    ‖properMeshForce z c Λ p q initial mask τ sN sX sE‖ ≤ 1 := by
  let w := meshWeight p q k
  let d := (r.binWidth : ℝ)
  let η := (q-p)/((k:ℝ)+1)
  let W := (r.width : ℝ)
  let ρ := d/(d+η)
  let D := sideSlope z c Λ initial mask
  let K := (1-ρ)*W+W*d/2
  have ha : 0 ≤ legA z ∧ legA z ≤ 1 := ⟨Real.sqrt_nonneg _,by linarith only [(legs_bounds hz).2.1]⟩
  have hb : 0 ≤ legB z ∧ legB z ≤ 1 := ⟨Real.sqrt_nonneg _,by linarith only [(legs_bounds hz).2.2.2]⟩
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hpq.le) (by positivity)
  have hW' : W = (r.qBox.hi : ℝ)-(r.pBox.lo : ℝ) := by simp [W,ProperRow.width]
  have hW : q-p ≤ W := by linarith only [hW',hp,hq]
  have hW0 : 0 ≤ W := (sub_nonneg.mpr hpq.le).trans hW
  have hWd : W = (pieces:ℝ)*d := by
    simp only [d,ProperRow.binWidth,Rat.cast_div,Rat.cast_natCast]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num [pieces])]
  have hd : 0 < d := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ pieces) hn
    linarith only [hW,hWd,h,hpq]
  have hpos : 0 < d+η := add_pos_of_pos_of_nonneg hd hη
  have hρ : 0 ≤ ρ := div_nonneg hd.le hpos.le
  have hρ1 : ρ ≤ 1 := (div_le_one hpos).mpr (le_add_of_nonneg_right hη)
  obtain ⟨bin,hbin⟩ := r.exists_bins hpq (k := k) hp hq
  let α := r.binCoeff sN bin w ρ
  let β := r.binCoeff sX bin w ρ
  let γ := r.binCoeff sE bin w ρ
  have hcoeff (s : Finset (Fin (k+1))) (j : ℕ) :=
    r.binCoeff_mem hpq hquad s bin (fun i => (hbin i).2) hd j
  have hγsum : d*(∑ j ∈ Finset.range pieces, γ j) = ρ*(∑ _ ∈ sE,w) := by
    rw [Finset.mul_sum]
    simp_rw [mul_comm d (γ _)]
    have hm (j : ℕ) : γ j*d = ρ*binMass sE bin w j := r.binCoeff_mul sE bin w ρ hd j
    simp only [hm]
    rw [← Finset.mul_sum,sum_binMass sE bin w (fun i _ => (hbin i).1)]
  have hhτ : ρ*τ ≤ legA z*W -
      if initial then (legA z*d)*(∑ j ∈ Finset.range pieces, γ j) else 0 := by
    cases initial
    · change ρ*τ ≤ legA z*W-0
      rw [sub_zero]
      apply (mul_le_of_le_one_left hτ hρ1).trans
      have hτu' : τ ≤ legA z*(q-p) := by simpa using hτu
      exact hτu'.trans (mul_le_mul_of_nonneg_left hW ha.1)
    · change ρ*τ ≤ legA z*W - (legA z*d)*(∑ j ∈ Finset.range pieces, γ j)
      rw [mul_assoc,hγsum]
      have hτu' : τ+legA z*(∑ _ ∈ sE,w) ≤ legA z*(q-p) := hτu
      have hi := mul_le_mul_of_nonneg_left hτu' hρ
      have hj : ρ*(legA z*(q-p)) ≤ legA z*W :=
        (mul_le_of_le_one_left (mul_nonneg ha.1 (sub_nonneg.mpr hpq.le)) hρ1).trans
          (mul_le_mul_of_nonneg_left hW ha.1)
      nlinarith only [hi,hj]
  have hcoarse := r.coarseForce_le bs h hr hchecked initial mask hm (ρ*τ) (mul_nonneg hρ hτ)
    α β γ (fun j _ => hcoeff sN j) (fun j _ => hcoeff sX j) (fun j _ => hcoeff sE j) hhτ
  let C := r.coarseForce z c Λ initial mask (ρ*τ) α β γ
  let F := properMeshForce z c Λ p q initial mask τ sN sX sE
  have eN := r.bin_approx hpq hquad sN bin (-normalFrame z) hbin hd hW
  have eX := r.bin_approx hpq hquad sX bin (-axisB z) hbin hd hW
  have eE := r.bin_approx hpq hquad sE bin (axisA z) hbin hd hW
  have hDs : ‖D‖ ≤ 3 := sideSlope_norm_le hz c Λ initial mask
  have hτW : τ ≤ W := by
    have h' : τ ≤ legA z*(q-p) := by
      cases initial
      · simpa using hτu
      · exact (le_add_of_nonneg_right (mul_nonneg ha.1
          (Finset.sum_nonneg fun _ _ => meshWeight_nonneg hpq.le hquad k))).trans hτu
    exact h'.trans ((mul_le_of_le_one_left (sub_nonneg.mpr hpq.le) ha.2).trans hW)
  have hτW' : τ*‖D‖ ≤ 3*W := by
    calc
      τ*‖D‖ ≤ W*‖D‖ := mul_le_mul_of_nonneg_right hτW (norm_nonneg _)
      _ ≤ W*3 := mul_le_mul_of_nonneg_left hDs hW0
      _ = 3*W := mul_comm ..
  have hshift : ‖τ • D-(ρ*τ) • D‖ ≤ (1-ρ)*(3*W) := by
    rw [←sub_smul,show τ-ρ*τ = (1-ρ)*τ by ring,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hτ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hτW' (sub_nonneg.mpr hρ1)
  have hdiff : ‖F-C‖ ≤ (1-ρ)*(3*W)+K*(1+legB z+legA z) := by
    let N := arcOn p q sN (-normalFrame z) -
      ∑ j ∈ Finset.range pieces, (α j*d) • (cis (r.midpoint j)*(-normalFrame z))
    let X := arcOn p q sX (-axisB z) -
      ∑ j ∈ Finset.range pieces, (β j*d) • (cis (r.midpoint j)*(-axisB z))
    let E := arcOn p q sE (axisA z) -
      ∑ j ∈ Finset.range pieces, (γ j*d) • (cis (r.midpoint j)*axisA z)
    have hN : ‖N‖ ≤ K := by simpa only [norm_neg,norm_normalFrame hz,mul_one] using eN
    have hX : ‖X‖ ≤ K*legB z := by simpa only [norm_neg,norm_axisB] using eX
    have hE : ‖E‖ ≤ K*legA z := by simpa only [norm_axisA] using eE
    have hf : F-C = (((τ • D-(ρ*τ) • D)+N)+X)+E := by
      dsimp [F,C,properMeshForce,ProperRow.coarseForce,N,X,E,D,sideBase,sideSlope]
      abel
    rw [hf]
    calc
      _ ≤ (‖τ • D-(ρ*τ) • D‖+‖N‖)+‖X‖+‖E‖ :=
        (norm_add_le _ _).trans (add_le_add_right
          ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
      _ ≤ ((1-ρ)*(3*W)+K)+K*legB z+K*legA z :=
        add_le_add (add_le_add (add_le_add hshift hN) hX) hE
      _ = _ := by ring
  have hLost : (1-ρ)*(6*W) ≤ 1/10000 := by
    have hf : 6*W ≤ 72*d := le_of_eq (by rw [hWd]; norm_num [pieces] <;> ring)
    have hs := ArcMesh.scale_loss_le hd hη (mul_nonneg (by norm_num) hW0) hf
    exact hs.trans (by linarith only [hFine])
  have hquadEq : W*d/2 = W^2/(2*pieces) := by
    rw [hWd]
    norm_num [pieces]
    ring
  have htotal : (1-ρ)*(3*W)+K*(1+legB z+legA z) ≤
      1/10000+(1+legA z+legB z)*(W^2/(2*pieces)) := by
    have hh : (1-ρ)*W*(1+legB z+legA z) ≤ (1-ρ)*W*3 :=
      mul_le_mul_of_nonneg_left (by linarith only [ha.2,hb.2])
        (mul_nonneg (sub_nonneg.mpr hρ1) hW0)
    dsimp only [K]
    rw [hquadEq]
    nlinarith only [hLost,hh]
  change ‖F‖ ≤ 1
  have hbound := (norm_add_le (F-C) C).trans (add_le_add (hdiff.trans htotal) hcoarse)
  rw [sub_add_cancel] at hbound
  exact hbound.trans (by change 1/10000+(1+legA z+legB z)*(W^2/(2*pieces)) +
      (1-1/10000-(1+legA z+legB z)*(W^2/(2*pieces))) ≤ 1; linarith)

end Bellman.SO2.S28
