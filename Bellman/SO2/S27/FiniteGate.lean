import Bellman.SO2.S27.GateBounds
import Bellman.SO2.S27.SharpRootBoxes

/-! A finite lower certificate combines one root enclosure with one fixed
weight vector and all its certified cut masks. -/
namespace Bellman.SO2.S27

open Set

structure GateRow where
  Z : RationalInterval
  U : RationalInterval
  angles : AngleBoxes

structure Gate where
  weights : Array ℚ
  split : ℚ
  masks : List ℕ

def Gate.weight (g : Gate) (f : Fin 10) : ℚ := g.weights[f.val]?.getD 0

def Gate.mass (g : Gate) : ℚ := ∑ f, g.weight f

def Gate.check (g : Gate) (B : ForestBoxes) (massUpper : ℚ) : Bool :=
  (List.finRange 10).all (fun f => decide (0 ≤ g.weight f)) &&
    decide (massUpper < g.mass) &&
    g.masks.all (fun mask => unitBox (B.cut mask g.weight g.split))

def GateRow.data (r : GateRow) : Option (ForestBoxes × ℚ) := do
  if !((rootBoxCheck r.Z r.U || sharpRootCheck r.Z r.U) && r.angles.check r.Z r.U) then none else
    let b ← forestBoxes r.Z r.U
    let m ← r.angles.massUpper r.Z r.U
    some (b,m)

def GateRow.check (r : GateRow) (gates : List Gate) : Bool :=
  match r.data with
  | none => false
  | some (b,m) => gates.all fun g => g.check b m

theorem GateRow.data_sound (z : Icc (1/4 : ℝ) S28.e27) {r : GateRow} {b : ForestBoxes} {m : ℚ}
    (hz : r.Z.Contains (z:ℝ)) (hc : r.data = some (b,m)) :
    b.Contains z (branchAngles z).1 (branchAngles z).2 ∧ candidateMass z ≤ (m:ℝ) := by
  unfold GateRow.data at hc
  split at hc
  · contradiction
  · rename_i h
    have checked : (rootBoxCheck r.Z r.U || sharpRootCheck r.Z r.U) = true ∧ r.angles.check r.Z r.U = true := by
      simpa only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true_iff] using h
    cases hB : forestBoxes r.Z r.U <;> cases hM : r.angles.massUpper r.Z r.U <;>
      simp only [hB,hM,bind,Option.bind,Option.some.injEq,reduceCtorEq,Prod.mk.injEq] at hc
    rcases hc with ⟨rfl,rfl⟩
    have hu : r.U.Contains (branchU z) := by
      rcases Bool.or_eq_true_iff.mp checked.1 with hBasic | hSharp
      · exact rootBoxCheck_sound z hz hBasic
      · exact sharpRootCheck_sound z hz hSharp
    exact ⟨forestBoxes_sound z hz hu hB,r.angles.massUpper_sound z hz hu checked.2 hM⟩

theorem GateRow.check_sound (z : Icc (1/4 : ℝ) S28.e27) {r : GateRow} {gates : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hc : r.check gates = true) {g : Gate} (hm : g ∈ gates) :
    (∀ f, 0 ≤ (g.weight f : ℝ)) ∧
    candidateMass z < ∑ f, (g.weight f : ℝ) ∧
    ∀ mask ∈ g.masks, ∀ n : ℂ, ‖n‖ = 1 →
      ‖prefixForce z (branchAngles z).1 (branchAngles z).2 n (fun f => g.weight f) g.split mask‖ ≤ 1 := by
  unfold GateRow.check at hc
  cases he : r.data with
  | none => simp [he] at hc
  | some v =>
    rcases v with ⟨B,M⟩
    rw [he] at hc
    have hf := r.data_sound z hz he
    have hgc := List.all_eq_true.mp hc g hm
    simp only [Gate.check,Bool.and_eq_true_iff] at hgc
    have hparam : (z:ℝ) ∈ Ioo 0 1 :=
      ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
    refine ⟨?_,?_,fun mask hmask n hn => B.checked_cut_le hparam hf.1 mask
      g.weight g.split (List.all_eq_true.mp hgc.2 mask hmask) hn⟩
    · intro f
      have hh : 0 ≤ g.weight f := of_decide_eq_true
        (List.all_eq_true.mp hgc.1.1 f (List.mem_finRange f))
      exact_mod_cast hh
    · apply hf.2.trans_lt
      have hh : M < g.mass := of_decide_eq_true hgc.1.2
      unfold Gate.mass at hh
      exact_mod_cast hh

/-- The certified weights bound any traversal whose actual chronological
cuts are represented by the stored masks. -/
theorem GateRow.mass_le_chain (z : Icc (1/4 : ℝ) S28.e27) {r : GateRow} {gates : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hc : r.check gates = true) {g : Gate} (hg : g ∈ gates)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k)
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f))
    (hcuts : ∀ j < k, ∃ mask ∈ g.masks, ∀ i : Fin 25, mask.testBit i.val = true ↔ visit i ≤ j) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ := by
  obtain ⟨hw,hM,hcut⟩ := r.check_sound z hz hc hg
  have hparam : (z:ℝ) ∈ Icc 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  apply (mul_le_mul_of_nonneg_right hM.le hm).trans
  refine finite_mass_le_traversal hparam x visit k m hs (fun f => g.weight f) hw g.split hv hforest ?_
  intro j hj
  obtain ⟨mask,hmask,he⟩ := hcuts j hj
  have hh := hcut mask hmask n hn
  unfold prefixForce at hh
  rw [forceAtLabel_cut] at hh
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and,he] using hh

end Bellman.SO2.S27
