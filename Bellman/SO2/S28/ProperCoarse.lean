import Bellman.SO2.S28.ProperForceSound

/-! The two box zonotopes are the force at the endpoints of the
permitted transfer interval. The upper endpoint depends on assigned
vertical mass on the initial side. -/
namespace Bellman.SO2.S28

open Set ComplexInterval

abbrev WeightedVector := ℂ × ℝ

noncomputable def weightedSum (vs : List WeightedVector) : ℂ :=
  (vs.map (fun v => v.2 • v.1)).sum

noncomputable def weights (vs : List WeightedVector) : ℝ := (vs.map Prod.snd).sum

private noncomputable def shifted (v : WeightedVector) (e : ℝ) (D : ℂ) : WeightedVector :=
  (v.1-e • D,v.2)

theorem weightedSum_append (xs ys : List WeightedVector) :
    weightedSum (xs++ys) = weightedSum xs + weightedSum ys := by
  simp [weightedSum]

private theorem weightedSum_shift (vs : List WeightedVector) (e : ℝ) (D : ℂ) :
    weightedSum (vs.map (fun v => shifted v e D)) =
      weightedSum vs - (e*weights vs) • D := by
  induction vs with
  | nil => simp [weightedSum,weights]
  | cons v vs ih =>
    rw [List.map_cons]
    change v.2 • (v.1-e • D) + weightedSum (vs.map (fun v => shifted v e D)) =
      v.2 • v.1 + weightedSum vs - (e*(v.2+weights vs)) • D
    rw [ih,smul_sub,smul_smul,mul_add,add_smul,mul_comm v.2 e]
    abel

def generatorContains (box : ComplexInterval) (val : WeightedVector) : Prop :=
  box.Contains val.1 ∧ val.2 ∈ Icc (0:ℝ) 1

private theorem shifted_sound {xs : List ComplexInterval} {ys : List WeightedVector}
    (h : List.Forall₂ generatorContains xs ys) {db : ComplexInterval} {D : ℂ}
    {eb : GridInterval} {e : ℝ} (hd : db.Contains D) (he : eb.Contains e) :
    List.Forall₂ generatorContains (xs.map (fun b => b.sub (db.smul eb)))
      (ys.map (fun v => shifted v e D)) := by
  induction h with
  | nil => exact .nil
  | cons h₁ _ ih => exact .cons ⟨sub_sound h₁.1 (smul_sound he hd),h₁.2⟩ ih

theorem checked_transfer_affine
    {base der : ComplexInterval} {B D : ℂ} {hi step : GridInterval} {H E τ : ℝ}
    {total : ℤ} (initial : Bool)
    {first vert : List ComplexInterval} {xs ys : List WeightedVector}
    (hb : base.Contains B) (hd : der.Contains D)
    (hh : hi.Contains H) (he : step.Contains E)
    (hxs : List.Forall₂ generatorContains first xs)
    (hys : List.Forall₂ generatorContains vert ys)
    (hlo : ZonotopeCheck.check base (first++vert) total = true)
    (hhi : ZonotopeCheck.check (base.add (der.smul hi))
      (first++(if initial then vert.map (fun g => g.sub (der.smul step)) else vert)) total = true)
    (hτ : 0 ≤ τ) (hτu : τ ≤ H - if initial then E*weights ys else 0) :
    ‖B + τ • D + weightedSum (xs++ys)‖ ≤ (total:ℝ)/GridInterval.scale := by
  let R := (total:ℝ)/GridInterval.scale
  let C := B + weightedSum (xs++ys)
  have hzero : ‖C‖ ≤ R := ZonotopeCheck.sound_of_forall₂ hb (List.rel_append hxs hys) hlo
  have hB := add_sound hb (smul_sound hh hd)
  have hupper : ‖C + (H - if initial then E*weights ys else 0) • D‖ ≤ R := by
    cases initial
    · have hi' := ZonotopeCheck.sound_of_forall₂ hB (List.rel_append hxs hys) hhi
      change ‖B + H • D + weightedSum (xs++ys)‖ ≤ R at hi'
      change ‖C + (H-0) • D‖ ≤ R
      rw [sub_zero,show C+H • D = B+H • D+weightedSum (xs++ys) by dsimp [C]; abel]
      exact hi'
    · have hi' := ZonotopeCheck.sound_of_forall₂ hB (List.rel_append hxs (shifted_sound hys hd he)) hhi
      change ‖B + H • D + weightedSum (xs++ys.map (fun v => shifted v E D))‖ ≤ R at hi'
      change ‖C + (H-E*weights ys) • D‖ ≤ R
      rw [weightedSum_append,weightedSum_shift] at hi'
      have eq : C+(H-E*weights ys) • D =
          B+H • D+(weightedSum xs+(weightedSum ys-(E*weights ys) • D)) := by
        rw [sub_smul]
        dsimp [C]
        rw [weightedSum_append]
        abel
      exact eq ▸ hi'
  have hbnd := norm_affine_le hτ hτu hzero hupper
  rw [show B+τ • D+weightedSum (xs++ys) = C+τ • D by dsimp [C]; abel]
  exact hbnd


noncomputable def ProperRow.binValues (r : ProperRow) (dir : ℂ)
    (coeff : ℕ → ℝ) : List WeightedVector :=
  (List.range pieces).map fun i => ((r.binWidth : ℝ) • (cis (r.midpoint i)*dir),coeff i)

theorem sum_list_range {V : Type*} [AddCommMonoid V] (n : ℕ) (f : ℕ → V) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  change _ = ((Finset.range n).val.map f).sum
  rw [Finset.range_val]
  rfl

theorem ProperRow.binValues_sum (r : ProperRow) (dir : ℂ) (α : ℕ → ℝ) :
    weightedSum (r.binValues dir α) =
      ∑ i ∈ Finset.range pieces, (α i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*dir) := by
  simp only [weightedSum,ProperRow.binValues,List.map_map,Function.comp_def,smul_smul,
    sum_list_range]

theorem ProperRow.binValues_weight (r : ProperRow) (dir : ℂ) (α : ℕ → ℝ) :
    weights (r.binValues dir α) = ∑ i ∈ Finset.range pieces, α i := by
  simp only [weights,ProperRow.binValues,List.map_map,Function.comp_def,sum_list_range]

theorem forall₂_map_same {ι α β : Type*} {s : List ι} {f : ι → α} {g : ι → β}
    {R : α → β → Prop} (h : ∀ i ∈ s, R (f i) (g i)) :
    List.Forall₂ R (s.map f) (s.map g) := by
  induction s with
  | nil => exact .nil
  | cons i s ih =>
    exact .cons (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem ProperRow.zonotope_bins_sound (r : ProperRow) (bs : ForceBoxes)
    {z c Λ : ℝ} (h : bs.Contains z c Λ) (hr : r.midpointCheck = true)
    (α β γ : ℕ → ℝ) (ha : ∀ i < pieces, α i ∈ Icc (0:ℝ) 1)
    (hb : ∀ i < pieces, β i ∈ Icc (0:ℝ) 1) (hc : ∀ i < pieces, γ i ∈ Icc (0:ℝ) 1) :
    List.Forall₂ generatorContains ((r.bins bs).map Prod.fst)
      (r.binValues (-normalFrame z) α) ∧
    List.Forall₂ generatorContains ((r.bins bs).map (fun x => x.2.1))
      (r.binValues (-axisB z) β) ∧
    List.Forall₂ generatorContains ((r.bins bs).map (fun x => x.2.2))
      (r.binValues (axisA z) γ) := by
  have hrot (i : ℕ) (hi : i ∈ List.range pieces) :
      (atAngle (r.midpoint i)).Contains (cis (r.midpoint i)) :=
    atAngle_sound (of_decide_eq_true ((List.all_eq_true.mp hr) i hi))
  have hn : bs.normal.Contains (normalFrame z) := by
    refine ⟨?_,?_⟩
    · simpa [ForceBoxes.normal,normalFrame,axisA,axisB] using h.2.1
    · simpa [ForceBoxes.normal,normalFrame,axisA,axisB] using h.1
  have hd := GridInterval.point_sound r.binWidth
  simp only [ProperRow.bins,ProperRow.binValues,List.map_map,Function.comp_def]
  refine ⟨forall₂_map_same ?_,forall₂_map_same ?_,forall₂_map_same ?_⟩
  · intro i hi
    exact ⟨by simpa only [mul_neg,smul_neg,neg_smul] using
      smul_sound (GridInterval.neg_sound hd) (mul_sound (hrot i hi) hn),ha i (List.mem_range.mp hi)⟩
  · intro i hi
    exact ⟨by simpa only [mul_neg,smul_neg,neg_smul] using
      smul_sound (GridInterval.neg_sound hd) (mul_sound (hrot i hi) (ofReal_sound h.2.1)),
      hb i (List.mem_range.mp hi)⟩
  · intro i hi
    exact ⟨smul_sound hd (mul_sound (hrot i hi) (imagBox_sound h.1)),hc i (List.mem_range.mp hi)⟩

theorem atomPair_mapped {L : List (ComplexInterval × ComplexInterval)} {R : List (ℂ × ℂ)}
    (h : List.Forall₂ ComplexIntervalPairContains L R) :
    List.Forall₂ ComplexInterval.Contains (L.map Prod.fst) (R.map Prod.fst) ∧
    List.Forall₂ ComplexInterval.Contains (L.map Prod.snd) (R.map Prod.snd) := by
  induction h with
  | nil => exact ⟨.nil,.nil⟩
  | cons h₁ _ ih => exact ⟨.cons h₁.1 ih.1,.cons h₁.2 ih.2⟩

noncomputable def ProperRow.coarseForce (r : ProperRow) (z c Λ : ℝ) (initial : Bool)
    (mask : ℕ) (τ : ℝ) (α β γ : ℕ → ℝ) : ℂ :=
  let atoms := if initial then initialAtomValues z c Λ else terminalAtomValues z c Λ
  atomValueSum (atoms.map Prod.fst) mask + τ • atomValueSum (atoms.map Prod.snd) mask +
    ∑ i ∈ Finset.range pieces, (α i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*(-normalFrame z)) +
    ∑ i ∈ Finset.range pieces, (β i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*(-axisB z)) +
    ∑ i ∈ Finset.range pieces, (γ i*(r.binWidth : ℝ)) • (cis (r.midpoint i)*axisA z)

theorem ProperRow.coarseForce_le (r : ProperRow) (bs : ForceBoxes)
    {z c Λ : ℝ} (h : bs.Contains z c Λ) (hr : r.midpointCheck = true)
    (hchecked : r.properForcesWith bs = true)
    (initial : Bool) (mask : ℕ) (hm : mask < if initial then 3 else 7)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (α β γ : ℕ → ℝ) (ha : ∀ i < pieces, α i ∈ Icc (0:ℝ) 1)
    (hb : ∀ i < pieces, β i ∈ Icc (0:ℝ) 1) (hc : ∀ i < pieces, γ i ∈ Icc (0:ℝ) 1)
    (hτu : τ ≤ legA z*(r.width : ℝ) -
      if initial then (legA z*(r.binWidth : ℝ))*(∑ i ∈ Finset.range pieces, γ i) else 0) :
    ‖r.coarseForce z c Λ initial mask τ α β γ‖ ≤
      1-1/10000-(1+legA z+legB z)*((r.width : ℝ)^2/(2*pieces)) := by
  let atoms := if initial then bs.initialAtoms else bs.terminalAtoms
  let values := if initial then initialAtomValues z c Λ else terminalAtomValues z c Λ
  let normals := (r.bins bs).map Prod.fst
  let horizontal := (r.bins bs).map (fun x => x.2.1)
  let vertical := (r.bins bs).map (fun x => x.2.2)
  let err := (((GridInterval.point 1).add bs.a).add bs.b).mul
    (GridInterval.point (r.width^2/(2*pieces)))
  let budget := GridInterval.scale-GridInterval.scale/10000-err.hi
  let hi := bs.a.mul (GridInterval.point r.width)
  let perBin := bs.a.mul (GridInterval.point r.binWidth)
  let base := atomSum (atoms.map Prod.fst) mask
  let der := atomSum (atoms.map Prod.snd) mask
  have hchecks : ZonotopeCheck.check base (normals++horizontal++vertical) budget = true ∧
      ZonotopeCheck.check (base.add (der.smul hi))
        (normals++horizontal++(if initial then vertical.map (fun g => g.sub (der.smul perBin))
          else vertical)) budget = true := by
    unfold ProperRow.properForcesWith at hchecked
    have both := Bool.and_eq_true_iff.mp hchecked
    cases initial
    · have hh := List.all_eq_true.mp both.2 mask
        (List.mem_range.mpr (show mask < 2^bs.terminalAtoms.length-1 from hm))
      exact Bool.and_eq_true_iff.mp hh
    · have hh := List.all_eq_true.mp both.1 mask
        (List.mem_range.mpr (show mask < 2^bs.initialAtoms.length-1 from hm))
      exact Bool.and_eq_true_iff.mp hh
  have hs : List.Forall₂ ComplexIntervalPairContains atoms values := by
    cases initial
    · exact terminalAtoms_sound h
    · exact initialAtoms_sound h
  have hPair := atomPair_mapped hs
  have hBin := r.zonotope_bins_sound bs h hr α β γ ha hb hc
  have hH := GridInterval.mul_sound h.1 (GridInterval.point_sound r.width)
  have hE := GridInterval.mul_sound h.1 (GridInterval.point_sound r.binWidth)
  have ht := checked_transfer_affine initial (atomSum_sound hPair.1 mask)
    (atomSum_sound hPair.2 mask) hH hE (List.rel_append hBin.1 hBin.2.1) hBin.2.2
    hchecks.1 hchecks.2 hτ (by simpa only [ProperRow.binValues_weight] using hτu)
  simp only [weightedSum_append,ProperRow.binValues_sum] at ht
  have hForce : ‖r.coarseForce z c Λ initial mask τ α β γ‖ ≤
      (budget : ℝ)/GridInterval.scale := by
    simpa only [ProperRow.coarseForce,add_assoc,values] using ht
  apply hForce.trans
  have hErr := GridInterval.mul_sound
    (GridInterval.add_sound (GridInterval.add_sound (GridInterval.point_sound 1) h.1) h.2.1)
    (GridInterval.point_sound (r.width^2/(2*pieces)))
  have hER : (1+legA z+legB z)*((r.width : ℝ)^2/(2*pieces)) ≤
      (err.hi : ℝ)/GridInterval.scale := by
    have hu := hErr.2
    simp only [GridInterval.rational,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at hu
    exact hu
  have hcast : (budget : ℝ)/GridInterval.scale =
      1 - 1/10000 - (err.hi : ℝ)/GridInterval.scale := by
    dsimp only [budget]
    push_cast
    norm_num [GridInterval.scale,sub_div]
  rw [hcast]
  linarith only [hER]

end Bellman.SO2.S28
