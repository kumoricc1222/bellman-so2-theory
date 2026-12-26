import Bellman.SO2.Approximation
import Bellman.SO2.Triangle

namespace Bellman.SO2
open Set
open scoped ENNReal

/-- Pass a uniform finite-chain lower bound to every rectifiable escaping curve. -/
theorem lower_of_finite_chains {z M : ℝ} (hz : z ∈ Ioo 0 1)
    (hfinite : ∀ xs : List ℂ, xs ≠ [] → ∀ m : ℝ, 0 ≤ m →
      (∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) →
      M*m ≤ chainLength xs)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (legA z*legB z*M) ≤ length γ := by
  classical
  rcases le_or_gt M 0 with hM | hM
  · have h : legA z*legB z*M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM
    rw [ENNReal.ofReal_of_nonpos h]
    exact zero_le _
  have hz0 := hz.1
  have hz1 := hz.2
  rw [ENNReal.ofReal_le_iff_le_toReal hγ]
  let a := legA z
  let b := legB z
  let C := b*‖firstNormal a b‖+a*‖secondNormal a b‖+1
  have ha : 0 < a := legA_pos hz1
  have hb : 0 < b := legB_pos hz0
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
  have hh := (hfinite xs hxs (a*b-C*ε) hm hgeometry).trans hlen
  change M*(a*b-C*ε) ≤ (length γ).toReal at hh
  rw [hlin] at hh
  linarith only [hh,hbad]

end Bellman.SO2
