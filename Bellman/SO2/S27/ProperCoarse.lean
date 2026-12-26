import Bellman.SO2.S27.ProperNumerics
import Bellman.SO2.S28.ProperMeshBound

namespace Bellman.SO2.S27

open Set ComplexInterval
open S28 (axisA axisB normalFrame initialAtomValues terminalAtomValues atomValueSum atomSum
  ComplexIntervalPairContains imagBox imagBox_sound WeightedVector generatorContains
  checked_transfer_affine weightedSum_append weights weightedSum sum_list_range
  forall₂_map_same atomPair_mapped)

noncomputable def cornerLegDirection (z : ℝ) : ℂ := ⟨legA z,-legB z⟩

noncomputable def cornerHypDirection (z : ℝ) : ℂ := ⟨2*(legA z*legB z),legA z*legA z-legB z*legB z⟩

noncomputable def cornerOffset (z ν : ℝ) (x hyp : Bool) : ℂ :=
  (if x then (-(ν*legB z)) • cornerLegDirection z else 0) +
    (if hyp then (-ν) • cornerHypDirection z else 0)

def ProperForceBoxes.Fits (boxes : ProperForceBoxes) (z c L ν : ℝ) : Prop :=
  boxes.1.Contains z c L ∧ boxes.2.1.Contains ν ∧
    boxes.2.2.1.Contains (L-c) ∧ boxes.2.2.2.Contains (L-2*c)

private theorem boxed_atoms {boxes : ProperForceBoxes} {z c L ν : ℝ}
    (h : boxes.Fits z c L ν) (initial : Bool) :
    List.Forall₂ ComplexIntervalPairContains (boxes.atoms initial)
      (if initial then initialAtomValues z c L else terminalAtomValues z c L) := by
  rcases boxes with ⟨bs,corner,first,last⟩
  have ha : (imagBox bs.a).Contains (axisA z) := imagBox_sound h.1.1
  have hb : (S28.realBox bs.b).Contains (axisB z) := ofReal_sound h.1.2.1
  have hc := h.1.2.2.1
  have hf := h.2.2.1
  have ht := h.2.2.2
  have hn : bs.normal.Contains (normalFrame z) := by
    exact ⟨by simpa [S28.ForceBoxes.normal,normalFrame,axisA,axisB] using h.1.2.1,
      by simpa [S28.ForceBoxes.normal,normalFrame,axisA,axisB] using h.1.1⟩
  have hxa (a : ℝ) : a • axisA z = ⟨0,a*legA z⟩ := by
    apply Complex.ext <;> simp [axisA,Complex.smul_re,Complex.smul_im]
  have hxb (b : ℝ) : b • axisB z = ((b*legB z : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [axisB,Complex.smul_re,Complex.smul_im]
  have hnb : (S28.realBox bs.b.neg).Contains (-axisB z) := by
    have he : -axisB z = ((-legB z : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [axisB]
    rw [he]
    exact ofReal_sound (GridInterval.neg_sound h.1.2.1)
  have hna : (imagBox bs.a.neg).Contains (-axisA z) := by
    have he : -axisA z = ⟨0,-legA z⟩ := by apply Complex.ext <;> simp [axisA]
    rw [he]
    exact imagBox_sound (GridInterval.neg_sound h.1.1)
  cases initial
  · refine .cons ⟨?_,hnb⟩ (.cons ⟨?_,hna⟩ (.cons ⟨smul_sound ht hn,hn⟩ .nil))
    · change (S28.realBox ((first.mul bs.b).neg)).Contains (-((L-c) • axisB z))
      rw [hxb,← Complex.ofReal_neg]
      exact ofReal_sound (GridInterval.neg_sound (GridInterval.mul_sound hf h.1.2.1))
    · change (imagBox (bs.c.mul bs.a)).Contains (c • axisA z)
      rw [hxa]
      exact imagBox_sound (GridInterval.mul_sound hc h.1.1)
  · refine .cons ⟨?_,ha⟩ (.cons ⟨?_,hb⟩ .nil)
    · change (imagBox (first.mul bs.a)).Contains ((L-c) • axisA z)
      rw [hxa]
      exact imagBox_sound (GridInterval.mul_sound hf h.1.1)
    · change (S28.realBox ((bs.c.mul bs.b).neg)).Contains (-(c • axisB z))
      rw [hxb,← Complex.ofReal_neg]
      exact ofReal_sound (GridInterval.neg_sound (GridInterval.mul_sound hc h.1.2.1))

private theorem offset_sound {boxes : ProperForceBoxes} {z c L ν : ℝ}
    (h : boxes.Fits z c L ν) (x hyp : Bool) :
    (boxes.offset x hyp).Contains (cornerOffset z ν x hyp) := by
  rcases boxes with ⟨bs,corner,first,last⟩
  have ha := h.1.1
  have hb := h.1.2.1
  have hv := h.2.1
  have hx : (ProperForceBoxes.cornerX (bs,corner,first,last)).Contains
      ((-(ν*legB z)) • cornerLegDirection z) :=
    smul_sound (GridInterval.neg_sound (GridInterval.mul_sound hv hb))
      ⟨ha,GridInterval.neg_sound hb⟩
  have hn : (ProperForceBoxes.cornerN (bs,corner,first,last)).Contains
      ((-ν) • cornerHypDirection z) :=
    smul_sound (GridInterval.neg_sound hv)
      ⟨GridInterval.mul_sound (by simpa only [Rat.cast_ofNat] using GridInterval.point_sound 2)
        (GridInterval.mul_sound ha hb),
      GridInterval.sub_sound (GridInterval.mul_sound ha ha) (GridInterval.mul_sound hb hb)⟩
  cases x <;> cases hyp
  · simpa [ProperForceBoxes.offset,cornerOffset] using
      ofReal_sound (a := 0) (by simpa only [Rat.cast_zero] using GridInterval.point_sound 0)
  · simpa [ProperForceBoxes.offset,cornerOffset] using hn
  · simpa [ProperForceBoxes.offset,cornerOffset] using hx
  · simpa [ProperForceBoxes.offset,cornerOffset] using add_sound hx hn

noncomputable def _root_.Bellman.SO2.UniformArcBins.binValues (r : UniformArcBins) (dir : ℂ)
    (coeff : ℕ → ℝ) : List WeightedVector :=
  (List.range r.count).map fun i => ((r.binWidth : ℝ) • (cis (r.midpoint i)*dir),coeff i)

theorem _root_.Bellman.SO2.UniformArcBins.binValues_sum (r : UniformArcBins) (dir : ℂ) (α : ℕ → ℝ) :
    weightedSum (r.binValues dir α) =
      ∑ i ∈ Finset.range r.count, (α i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*dir) := by
  simp only [weightedSum,UniformArcBins.binValues,List.map_map,Function.comp_def,smul_smul,
    sum_list_range]

theorem _root_.Bellman.SO2.UniformArcBins.binValues_weight (r : UniformArcBins) (dir : ℂ) (α : ℕ → ℝ) :
    weights (r.binValues dir α) = ∑ i ∈ Finset.range r.count, α i := by
  simp only [weights,UniformArcBins.binValues,List.map_map,Function.comp_def,sum_list_range]

private theorem generators_sound {boxes : ProperForceBoxes} {z c L ν : ℝ}
    (h : boxes.Fits z c L ν) (r : UniformArcBins) (hr : midpointsGood r = true)
    (α β γ : ℕ → ℝ) (ha : ∀ i < r.count, α i ∈ Icc (0:ℝ) 1)
    (hb : ∀ i < r.count, β i ∈ Icc (0:ℝ) 1) (hc : ∀ i < r.count, γ i ∈ Icc (0:ℝ) 1) :
    List.Forall₂ generatorContains (boxes.generators r).1
      (r.binValues (-normalFrame z) α ++ r.binValues (-axisB z) β) ∧
    List.Forall₂ generatorContains (boxes.generators r).2 (r.binValues (axisA z) γ) := by
  have hrot (i : ℕ) (hi : i ∈ List.range r.count) :
      (atAngle (r.midpoint i)).Contains (cis (r.midpoint i)) :=
    atAngle_sound (of_decide_eq_true ((List.all_eq_true.mp hr) i hi))
  have hn : boxes.1.normal.Contains (normalFrame z) := by
    exact ⟨by simpa [S28.ForceBoxes.normal,normalFrame,axisA,axisB] using h.1.2.1,
      by simpa [S28.ForceBoxes.normal,normalFrame,axisA,axisB] using h.1.1⟩
  have hd := GridInterval.point_sound r.binWidth
  simp only [ProperForceBoxes.generators,UniformArcBins.binValues,List.map_map,Function.comp_def]
  refine ⟨List.rel_append (forall₂_map_same ?_) (forall₂_map_same ?_),forall₂_map_same ?_⟩
  · intro i hi
    exact ⟨by simpa only [mul_neg,smul_neg,neg_smul] using
      smul_sound (GridInterval.neg_sound hd) (mul_sound (hrot i hi) hn),ha i (List.mem_range.mp hi)⟩
  · intro i hi
    exact ⟨by simpa only [mul_neg,smul_neg,neg_smul] using
      smul_sound (GridInterval.neg_sound hd) (mul_sound (hrot i hi) (ofReal_sound h.1.2.1)),
      hb i (List.mem_range.mp hi)⟩
  · intro i hi
    exact ⟨smul_sound hd (mul_sound (hrot i hi) (imagBox_sound h.1.1)),hc i (List.mem_range.mp hi)⟩

noncomputable def _root_.Bellman.SO2.UniformArcBins.properCoarse (r : UniformArcBins) (z c L ν : ℝ)
    (initial x hyp : Bool) (mask : ℕ) (τ : ℝ) (α β γ : ℕ → ℝ) : ℂ :=
  S28.sideBase z c L initial mask + cornerOffset z ν x hyp +
    τ • S28.sideSlope z c L initial mask +
    ∑ i ∈ Finset.range r.count, (α i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*(-normalFrame z)) +
    ∑ i ∈ Finset.range r.count, (β i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*(-axisB z)) +
    ∑ i ∈ Finset.range r.count, (γ i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*axisA z)

theorem ProperForceBoxes.coarse_le {boxes : ProperForceBoxes} {z c L ν : ℝ}
    (h : boxes.Fits z c L ν) (r : UniformArcBins) (hr : midpointsGood r = true)
    (initial allowHyp x hyp zeroOnly : Bool) (hmHyp : (x,hyp) ∈ cornerStates allowHyp)
    (hchecked : boxes.checkSideMode r initial allowHyp zeroOnly = true)
    (mask : ℕ) (hm : mask < if initial then 3 else 7) (τ : ℝ) (hτ : 0 ≤ τ) (hzero : zeroOnly = true → τ = 0)
    (α β γ : ℕ → ℝ) (ha : ∀ i < r.count, α i ∈ Icc (0:ℝ) 1)
    (hb : ∀ i < r.count, β i ∈ Icc (0:ℝ) 1) (hc : ∀ i < r.count, γ i ∈ Icc (0:ℝ) 1)
    (hτu : τ ≤ legA z*(r.width : ℝ) -
      if initial then (legA z*(r.binWidth : ℝ))*(∑ i ∈ Finset.range r.count, γ i) else 0) :
    ‖r.properCoarse z c L ν initial x hyp mask τ α β γ‖ ≤
      1-1/10000-(1+legA z+legB z)*((r.width : ℝ)^2/(2*r.count)) := by
  let atoms := boxes.atoms initial
  let values := if initial then initialAtomValues z c L else terminalAtomValues z c L
  let gen := boxes.generators r
  let hi := boxes.1.a.mul (GridInterval.point r.width)
  let perBin := boxes.1.a.mul (GridInterval.point r.binWidth)
  let base := (atomSum (atoms.map Prod.fst) mask).add (boxes.offset x hyp)
  let der := atomSum (atoms.map Prod.snd) mask
  have hlen : mask < 2^atoms.length-1 := by
    cases initial <;> simpa [atoms,ProperForceBoxes.atoms,show (2:ℕ)^3-1=7 by decide,
      show (2:ℕ)^2-1=3 by decide] using hm
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hchecked mask (List.mem_range.mpr hlen))
    (x,hyp) hmHyp
  have hlo : ZonotopeCheck.check base (gen.1++gen.2) (boxes.budget r) = true :=
    (Bool.and_eq_true_iff.mp hh).1
  have hhi : zeroOnly = false → ZonotopeCheck.check (base.add (der.smul hi))
      (gen.1++(if initial then gen.2.map (fun g => g.sub (der.smul perBin)) else gen.2))
      (boxes.budget r) = true := fun hz => by
        simpa only [hz,Bool.false_or] using (Bool.and_eq_true_iff.mp hh).2
  have hPair := atomPair_mapped (boxed_atoms h initial)
  have hBin := generators_sound h r hr α β γ ha hb hc
  have hH := GridInterval.mul_sound h.1.1 (GridInterval.point_sound r.width)
  have hE := GridInterval.mul_sound h.1.1 (GridInterval.point_sound r.binWidth)
  have hb := add_sound (S28.atomSum_sound hPair.1 mask) (offset_sound h x hyp)
  have hForce : ‖r.properCoarse z c L ν initial x hyp mask τ α β γ‖ ≤
      (boxes.budget r : ℝ)/GridInterval.scale := by
    cases hz : zeroOnly
    · have ht := checked_transfer_affine initial hb
        (S28.atomSum_sound hPair.2 mask) hH hE hBin.1 hBin.2 hlo (hhi hz) hτ
        (by simpa only [UniformArcBins.binValues_weight] using hτu)
      simpa only [weightedSum_append,UniformArcBins.binValues_sum,UniformArcBins.properCoarse,
        S28.sideBase,S28.sideSlope,add_assoc] using ht
    · have ht := ZonotopeCheck.sound_of_forall₂ hb (List.rel_append hBin.1 hBin.2) hlo
      change ‖_ + weightedSum (_ ++ _)‖ ≤ _ at ht
      simpa only [hzero hz,zero_smul,add_zero,weightedSum_append,UniformArcBins.binValues_sum,
        UniformArcBins.properCoarse,S28.sideBase,add_assoc] using ht
  apply hForce.trans
  have hErr := GridInterval.mul_sound
    (GridInterval.add_sound (GridInterval.add_sound (GridInterval.point_sound 1) h.1.1) h.1.2.1)
    (GridInterval.point_sound (r.width^2/(2*r.count)))
  have hER : (1+legA z+legB z)*((r.width : ℝ)^2/(2*r.count)) ≤
      ((boxes.meshError r).hi : ℝ)/GridInterval.scale := by
    have hu := hErr.2
    simp only [GridInterval.rational,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at hu
    exact hu
  have hcast : (boxes.budget r : ℝ)/GridInterval.scale =
      1 - 1/10000 - ((boxes.meshError r).hi : ℝ)/GridInterval.scale := by
    unfold ProperForceBoxes.budget
    push_cast
    norm_num [GridInterval.scale,sub_div]
  rw [hcast]
  linarith only [hER]

end Bellman.SO2.S27
