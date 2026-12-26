import Bellman.SO2.S27.LowFiniteLower
import Bellman.SO2.S27.LowerReduction
import Bellman.SO2.S28.LowerReduction

namespace Bellman.SO2.S27
open Set

private theorem radius_mass_lt_one_of_row (z : Icc (1/4 : ℝ) S28.e27)
    (r : LowGateRows.Row) (hzr : r.data.Z.Contains (z:ℝ)) (hz : (z:ℝ) ≤ 67/250) :
    legA z * legB z * candidateMass z < 1 := by
  have he : 0 < r.gates.length := by rw [r.mask_alphabet.1]; decide
  let g := r.gates[0]
  have hg : g ∈ r.gates := List.getElem_mem he
  have hmass := (r.data.check_sound z hzr r.valid hg).2.1
  have hcap : g.mass < 20/9 := of_decide_eq_true (List.all_eq_true.mp r.cap g hg)
  have hcast : (g.mass : ℝ) < (20:ℝ)/9 := by
    have h : (g.mass : ℝ) < ((20/9 : ℚ) : ℝ) := Rat.cast_lt.mpr hcap
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hmass' : candidateMass z < (20:ℝ)/9 :=
    hmass.trans (by simpa only [Gate.mass,Rat.cast_sum] using hcast)
  have hz0 : 0 < (z:ℝ) := by linarith only [z.2.1]
  have hz1 : (z:ℝ) < 1 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hprod : 0 < legA z * legB z := mul_pos (legA_pos hz1) (legB_pos hz0)
  have hrad : legA z * legB z ≤ (9:ℝ)/20 := by
    apply (sq_le_sq₀ hprod.le (by norm_num)).mp
    rw [mul_pow,legA_sq hz1.le,legB_sq hz0.le]
    have hm := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1-(z:ℝ)-67/250 by linarith only [hz])
    nlinarith only [hm]
  have h₁ := mul_lt_mul_of_pos_left hmass' hprod
  have h₂ := mul_le_mul_of_nonneg_right hrad (show 0 ≤ (20:ℝ)/9 by norm_num)
  nlinarith only [h₁,h₂]

/-- The one branch of the low-parameter order table that requires a
continuous-support certificate. The data are the actual extreme contacts. -/
def LowContinuousBound (z : Icc (1/4 : ℝ) S28.e27) : Prop :=
  ∀ (xs : List ℂ) (A : S28.Anchors xs) (pt : Fin 25 → ℂ) (order : List (Fin 25)) (d : ℕ) (m : ℝ),
    xs.Nodup →
    (∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ) →
    (∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) →
    0 ≤ m →
    (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) →
    AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt →
    CyclicEndRemoval (List.finRange 25) order → (∀ i, pt i ∈ xs) →
    pt 24 = xs.get A.first → pt 12 = xs.get A.middle → pt 0 = xs.get A.last →
    order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) →
    OrderCover.consume LowOrderCover.config LowOrderCover.start (LowOrderCover.project order) = some d →
    d.testBit 0 = true → candidateMass z*m ≤ chainLength xs

theorem finite_lower_of_low_rows (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hright : (z : ℝ) < S28.e27) (hz : (z:ℝ) ≤ 67/250)
    (r : LowGateRows.Row) (hzr : r.data.Z.Contains (z:ℝ))
    (hA : LowContinuousBound z) (xs : List ℂ) (hne : xs ≠ []) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs := by
  apply finite_lower_of_anchored z (radius_mass_lt_one_of_row z r hzr hz).le _ xs hne hm hs
  intro ys A hy hey hmin m hm hsy
  rcases LowOrderCover.shortest_lower_or_ordered_of_row z hleft hright r hzr A hy hey hmin hm hsy with
    hl | ⟨pt,order,d,hpt,hcy,hmem,hF,hM,hT,ht,hrun,hbit⟩
  · exact hl
  · exact hA ys A pt order d m hy hey hmin hm hsy hpt hcy hmem hF hM hT ht hrun hbit

theorem low_finite_lower_of_continuous (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hright : (z : ℝ) < S28.e27) (hz : (z:ℝ) ≤ 51/200)
    (hA : LowContinuousBound z) (xs : List ℂ) (hne : xs ≠ []) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs := by
  obtain ⟨r,hzr⟩ := LowGateRows.exists_row z hz
  exact finite_lower_of_low_rows z hleft hright (hz.trans (by norm_num)) r hzr hA xs hne hm hs

theorem exact_of_low_rows (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hz : (z:ℝ) ≤ 67/250)
    (r : LowGateRows.Row) (hzr : r.data.Z.Contains (z:ℝ)) (hA : LowContinuousBound z) :
    optimum z = length (candidate z) := by
  have hright : (z:ℝ) < S28.e27 := by linarith only [hz,S28.e27_mem_Ioo.1]
  apply le_antisymm
  · exact sInf_le ⟨candidate z,candidate_escapes z,candidate_rectifiable z,rfl⟩
  · apply le_sInf
    rintro length' ⟨γ,he,hr,rfl⟩
    apply lower_of_finite_certificate z _ γ hr he
    intro xs hxs _ hm hs
    exact finite_lower_of_low_rows z hleft hright hz r hzr hA xs hxs hm hs

/-- On the low interval a continuous-case certificate supplies the final
lower bound for all rectifiable escape curves. -/
theorem low_global_lower_of_continuous (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hright : (z : ℝ) < S28.e27) (hz : (z:ℝ) ≤ 51/200)
    (hA : LowContinuousBound z) (γ : Curve) (hr : Rectifiable γ) (he : EscapesAt z γ) :
    length (candidate z) ≤ length γ :=
  lower_of_finite_certificate z (fun xs hxs _ hm hs =>
    low_finite_lower_of_continuous z hleft hright hz hA xs hxs hm hs) γ hr he


theorem low_exact_of_continuous (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hz : (z:ℝ) ≤ 51/200)
    (hA : LowContinuousBound z) : optimum z = length (candidate z) := by
  have hright : (z:ℝ) < S28.e27 := by linarith only [hz,S28.e27_mem_Ioo.1]
  apply le_antisymm
  · exact sInf_le ⟨candidate z,candidate_escapes z,candidate_rectifiable z,rfl⟩
  · apply le_sInf
    rintro l ⟨γ,he,hr,rfl⟩
    exact low_global_lower_of_continuous z hleft hright hz hA γ hr he

end Bellman.SO2.S27
