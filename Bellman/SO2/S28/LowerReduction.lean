import Bellman.SO2.S28.ArcVisitBarriers
import Bellman.SO2.S28.Interfaces
import Bellman.SO2.Triangle

/-! Reduce the S28 lower bound for arbitrary rectifiable curves to the
A-case of a finite shortest extreme traversal with six support barriers. -/

open Set
open scoped ENNReal

namespace Bellman.SO2.S28

theorem candidateMass_pos (z : Icc e27 S29.e28) : 0 < candidateMass z := by
  have hz := e27_e28_subset_parameterBand z.2
  have hs := (branchAngles_spec z).1
  have hsector := (sector_angle_mem hz hs).2
  have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hsector.2
    (hsector.1.trans' (by linarith only [Real.pi_pos]))
  have hm := (transfer_margins z).2.1
  have hq : Real.sin (branchAngles z).2 < 0 := hsin
  have hpq : (branchAngles z).1 ≤ (branchAngles z).2 := hs.2.1
  dsimp only [candidateMass]
  linarith only [hm,hq,hpq]

/-- The remaining finite lower-bound obligation after applying the
geometric contact-order and B/C estimates. -/
def ACaseLowerBound (z : Icc e27 S29.e28) : Prop :=
  ∀ (xs : List ℂ) (A : Anchors xs) (pt : S29.Mark → ℂ) (m : ℝ),
    ContactAssignment A z pt →
    xs.Nodup →
    (∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ) →
    (∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) →
    0 ≤ m →
    (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) →
    (xs.idxOf (pt S29.Mark.r) ≤ A.first.val ∧ xs.idxOf (pt S29.Mark.s) ≤ A.first.val ∧
      A.middle.val ≤ xs.idxOf (pt S29.Mark.p) ∧ A.middle.val ≤ xs.idxOf (pt S29.Mark.q)) →
    (∀ (slot : Slot) (α : ℝ), α ∈ Ioo (-Real.arcsin (legB z)) 0 →
      ∀ x ∈ xs, SupportsOn {y | y ∈ xs} (cis (A.angle+slot.angle (Real.arcsin (legB z)) α)) x →
        slot.barrier A.first.val A.middle.val (xs.idxOf x)) →
    candidateMass z * m ≤ chainLength xs

theorem finite_lower_of_a_case (z : Icc e27 S29.e28) (hA : ACaseLowerBound z)
    (xs : List ℂ) (hne : xs ≠ []) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs := by
  let K : Set ℂ := {x | x ∈ xs}
  obtain ⟨base,hn,he,hull,hbase,hmin⟩ := exists_shortest_extreme_traversal xs
  have hne' : base ≠ [] := by
    obtain ⟨x,rest,hxs⟩ := List.exists_cons_of_ne_nil hne
    have hx := subset_convexHull ℝ K (show x ∈ K by simp [K,hxs])
    intro hnil
    rw [← hull,hnil] at hx
    simp at hx
  obtain ⟨x,hx⟩ := Set.nonempty_def.mpr ((show {x | x ∈ base}.Nonempty by
    obtain ⟨u,us,he⟩ := List.exists_cons_of_ne_nil hne'
    exact ⟨u,by simp [he]⟩))
  have hsupport (n : ℂ) : support {y | y ∈ base} n = support K n := by
    rw [← support_convexHull_eq ((List.finite_toSet base).isCompact) ⟨x,hx⟩ n,
      hull, support_convexHull_eq ((List.finite_toSet xs).isCompact)]
    obtain ⟨p,ps,hxs⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨p,by simp [K,hxs]⟩
  have hs' (n : ℂ) (hu : ‖n‖ = 1) :
      m ≤ supportCost (legA z) (legB z) {y | y ∈ base} n := by
    simpa only [supportCost,hsupport] using hs n hu
  rcases flat_or_oriented_anchors base hne' hn with hflat | ⟨ys,hy,⟨A⟩⟩
  · obtain ⟨p,hp,n,hu,hflat⟩ := hflat
    have hz := e27_e28_subset_parameterBand z.2
    have hz0 : 0 ≤ (z : ℝ) := by linarith only [hz.1]
    have hz1 : (z : ℝ) ≤ 1 := by linarith only [hz.2]
    have h := (hs' n hu).trans (S29.supportCost_le_of_zero_width (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (legs_sq hz0 hz1) hp hu hflat)
    have hM := candidateMass_pos z
    have hc := candidate_atlas_length_lt_one z
    rw [candidate_atlas_length] at hc
    have hl := chainLength_nonneg base
    change m ≤ legA z*legB z*chainLength base at h
    have hprod := mul_le_mul_of_nonneg_right h hM.le
    have hbound := mul_le_mul_of_nonneg_right hc.le hl
    exact (show candidateMass z*m ≤ chainLength base by nlinarith only [hprod,hbound]).trans hbase
  · have hL : chainLength ys = chainLength base := by
      rcases hy with rfl | rfl
      · rfl
      · exact chainLength_reverse _
    have hymem (x : ℂ) : x ∈ ys ↔ x ∈ base := by rcases hy with rfl | rfl <;> simp
    have hyeq : {x | x ∈ ys} = {x | x ∈ base} := Set.ext hymem
    have hyp : ys.Perm base := by
      rcases hy with rfl | rfl
      · exact .rfl
      · exact List.reverse_perm _
    have hm' : ∀ ws, ws.Perm ys → chainLength ys ≤ chainLength ws :=
      fun ws hp => hL.le.trans (hmin ws (hp.trans hyp))
    have hny : ys.Nodup := hn.perm hyp.symm
    have hey : ∀ x ∈ ys, x ∈ (convexHull ℝ {x | x ∈ ys}).extremePoints ℝ := by
      rw [hyeq,hull,← he]
      exact fun _ hx => (hymem _).mp hx
    have hsy (n : ℂ) (hu : ‖n‖ = 1) :
        m ≤ supportCost (legA z) (legB z) {x | x ∈ ys} n := by rw [hyeq]; exact hs' n hu
    obtain ⟨pt,hpt⟩ := exists_contact_assignment A z
    by_cases hshort : chainLength ys < (candidateMass z+1/1000)*m
    · have h₁ := hsy (cis A.angle) (norm_cis _)
      have h₂ := hsy (-cis A.angle) (by simp)
      have hh := hA ys A pt m hpt hny hey hm' hm hsy
        (actual_base_barriers z hpt hny hey hm' hm h₁ h₂ hshort)
        (fun slot α ha x hx hmax => actual_arc_barrier z hpt hny hey hm' hm h₁ h₂ hshort
          slot ha hx hmax)
      exact hh.trans (hL.le.trans hbase)
    · have h := le_of_not_gt hshort
      have hbound : candidateMass z*m ≤ (candidateMass z+1/1000)*m :=
        mul_le_mul_of_nonneg_right (by linarith) hm
      exact hbound.trans (h.trans (hL.le.trans hbase))

/-- Once the A-case bound is provided, the lower estimate passes from
finite chains to all rectifiable escaping curves. -/
theorem lower_of_a_case (z : Icc e27 S29.e28) (hA : ACaseLowerBound z)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (atlasLength z (branchAngles z).1 (branchAngles z).2) ≤ length γ := by
  have hz := e27_e28_subset_parameterBand z.2
  have hz0 : 0 < (z : ℝ) := by linarith only [hz.1]
  have hz1 : (z : ℝ) < 1 := by linarith only [hz.2]
  rw [candidate_atlas_length, ENNReal.ofReal_le_iff_le_toReal hγ]
  let a := legA z
  let b := legB z
  let M := candidateMass z
  let C := b*‖firstNormal a b‖+a*‖secondNormal a b‖+1
  have ha : 0 < a := legA_pos hz1
  have hb : 0 < b := legB_pos hz0
  have hM : 0 < M := candidateMass_pos z
  have hC : 0 < C := by dsimp [C]; positivity
  change a*b*M ≤ (length γ).toReal
  by_contra! hbad
  let ε := (a*b*M-(length γ).toReal)/(2*C*M)
  have hε : 0 < ε := div_pos (sub_pos.2 hbad) (by positivity)
  obtain ⟨xs,hxs,hlen,hnear⟩ := exists_polygon_near_curve γ hγ hε
  have hcompact : IsCompact {x | x ∈ xs} := (List.finite_toSet _).isCompact
  have hgeometry (n : ℂ) (hn : ‖n‖ = 1) :
      a*b-C*ε ≤ supportCost a b {x | x ∈ xs} n := by
    have hnear' : ∀ p ∈ range γ, ∃ q ∈ {q | q ∈ xs}, dist p q ≤ ε := by
      intro p hp
      obtain ⟨q,hq,hd⟩ := hnear p hp
      exact ⟨q,hq,hd.le⟩
    have h₁ := support_le_of_near (range_nonempty γ) hcompact hnear' (firstNormal a b * n)
    have h₂ := support_le_of_near (range_nonempty γ) hcompact hnear' (secondNormal a b * n)
    have h₃ := support_le_of_near (range_nonempty γ) hcompact hnear' n
    rw [norm_mul,hn,mul_one] at h₁ h₂
    rw [hn,one_mul] at h₃
    have hh := (escapesAt_iff_supportCost hz0 hz1 γ).mp he n hn
    change a*b ≤ supportCost a b (range γ) n at hh
    unfold supportCost at hh ⊢
    dsimp only [C]
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ hb.le,mul_le_mul_of_nonneg_left h₂ ha.le,h₃]
  have hprod : C*ε*M = (a*b*M-(length γ).toReal)/2 := by
    unfold ε
    field_simp [hM.ne',hC.ne']
    ring
  have hlin : M*(a*b-C*ε) = (a*b*M+(length γ).toReal)/2 := by
    calc
      _ = a*b*M-C*ε*M := by ring
      _ = _ := by rw [hprod]; ring
  have hm : 0 ≤ a*b-C*ε := by
    apply nonneg_of_mul_nonneg_right _ hM
    rw [hlin]
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hM.le) ENNReal.toReal_nonneg)
      (by norm_num)
  have hh := (finite_lower_of_a_case z hA xs hxs hm hgeometry).trans hlen
  change M*(a*b-C*ε) ≤ (length γ).toReal at hh
  rw [hlin] at hh
  linarith only [hh,hbad]

end Bellman.SO2.S28
