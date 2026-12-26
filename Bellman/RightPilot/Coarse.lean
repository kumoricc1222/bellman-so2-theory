import Bellman.RightPilot.Mass
import Bellman.RightPilot.Weights

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot
namespace Scalar

theorem aExpr_val (z y : ℝ) : S27.aExpr.value z y = legA z := by
  change Real.sqrt (((1 : ℚ) : ℝ) - z) = Real.sqrt (1-z)
  rw [Rat.cast_one]

theorem bExpr_val (z y : ℝ) : S27.bExpr.value z y = legB z := by
  simp [S27.bExpr, S27.zExpr, RationalInterval.Expression.value, legB]

theorem akExpr_val (z y : ℝ) : akExpr.value z y = legA z * k z := by
  simp only [akExpr, s26kExpr, RationalInterval.Expression.value]
  rw [aExpr_val]
  unfold k; push_cast; ring

theorem A0Expr_val (z y : ℝ) : A0Expr.value z y = A0 z y := by
  simp only [A0Expr, s26dExpr, S27.zExpr, yExpr, RationalInterval.Expression.value, A0, d]
  rw [aExpr_val]
  push_cast; ring_nf

theorem B0Expr_val (z y : ℝ) : B0Expr.value z y = B0 z y := by
  simp only [B0Expr, s26kExpr, S27.zExpr, yExpr, RationalInterval.Expression.value, B0]
  rw [akExpr_val, aExpr_val]
  unfold k; push_cast; ring_nf

theorem nuExpr_val (z y : ℝ) : nuExpr.value z y = nu z y := by
  simp only [nuExpr, RationalInterval.Expression.value, yExpr, s26kExpr, s26dExpr]
  rw [A0Expr_val, B0Expr_val, aExpr_val, bExpr_val]
  unfold nu d k; push_cast; ring

theorem etaExpr_val (z y : ℝ) : etaExpr.value z y = eta z y := by
  simp only [etaExpr, RationalInterval.Expression.value, S27.zExpr, yExpr, s26dExpr]
  rw [A0Expr_val, aExpr_val, bExpr_val]
  unfold eta d; push_cast; ring

theorem lam2Expr_val (z y : ℝ) : lam2Expr.value z y = lam2 z y := by
  simp only [lam2Expr, RationalInterval.Expression.value]
  rw [etaExpr_val, nuExpr_val, aExpr_val]
  rfl

theorem lam1Expr_val (z y : ℝ) : lam1Expr.value z y = lam1 z y := by
  simp only [lam1Expr, RationalInterval.Expression.value, S27.zExpr, yExpr, s26dExpr]
  rw [A0Expr_val, nuExpr_val, aExpr_val, bExpr_val]
  unfold lam1 d; push_cast; ring


def L : RationalInterval.Expression := .add lam1Expr lam2Expr

theorem L_val (z y : ℝ) : L.value z y = lam1 z y + lam2 z y := by
  simp only [L, RationalInterval.Expression.value, lam1Expr_val, lam2Expr_val]

def Box (e : RationalInterval.Expression) (Z Y : RationalInterval) (l h : ℚ) : Prop :=
  e.gridLo Z Y l = true ∧ e.gridHi Z Y h = true

instance (e : RationalInterval.Expression) (Z Y : RationalInterval) (l h : ℚ) :
    Decidable (Box e Z Y l h) := by unfold Box; infer_instance

theorem Box.sound {e : RationalInterval.Expression} {Z Y : RationalInterval}
    {l h : ℚ} {z y : ℝ} (hc : Box e Z Y l h) (hz : Z.Contains z) (hy : Y.Contains y) :
    e.value z y ∈ Icc (l:ℝ) (h:ℝ) :=
  ⟨(lt_of_gridLo hz hy hc.1).le,(lt_of_gridHi hz hy hc.2).le⟩

end Scalar
open Scalar

def Coarse (z : ℝ) : Prop :=
  (lam1 z (yRoot z) + lam2 z (yRoot z) ∈ Icc (94/100:ℝ) (97/100)) ∧
  (nu z (yRoot z) ∈ Icc (562/1000:ℝ) (575/1000)) ∧
    eta z (yRoot z) ∈ Icc (49/100:ℝ) (497/1000)

private theorem coarse_band {z : ℝ} (Z Y : RationalInterval)
    (lo : (6/25 : ℝ) ≤ Z.lo) (hi : (Z.hi : ℝ) ≤ 1/4) (hz : Z.Contains z)
    (h : yRootBoxCheck (.point Z.lo) Y = true ∧ yRootBoxCheck (.point Z.hi) Y = true ∧
      Box L Z Y (94/100) (97/100) ∧ Box nuExpr Z Y (562/1000) (575/1000) ∧
      Box etaExpr Z Y (49/100) (497/1000)) : Coarse z := by
  have hy := root_window Z Y lo hi hz h.1 h.2.1
  obtain ⟨l,n,e⟩ := h.2.2
  have result := And.intro (l.sound hz hy) (And.intro (n.sound hz hy) (e.sound hz hy))
  rw [L_val, nuExpr_val, etaExpr_val] at result
  push_cast at result
  exact result

set_option maxHeartbeats 0 in
theorem coarse_weights {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) : Coarse z := by
  have u : z ≤ (24056/100000 : ℝ) := by
    have h := zEvent_spec.1.2
    norm_num [zEventHi] at h
    linarith only [b, h]
  by_cases h : z ≤ 24028/100000
  · apply coarse_band ⟨6/25, 24028/100000⟩ ⟨2774/10000, 2778/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [a,h]
    · decide +kernel
  · apply coarse_band ⟨24028/100000, 24056/100000⟩ ⟨2771/10000, 2775/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h,u]
    · decide +kernel

theorem small_positive {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    (∀ i, 0 ≤ small z σ i) ∧ small z σ 3 ≤ small z σ 0 + legA z * small z σ 2 := by
  obtain ⟨⟨hl, _⟩,⟨ht, _⟩,⟨he, he'⟩⟩ := coarse_weights a b
  have ha := (legA_pos (show z < 1 by linarith [zEvent_mem_slab.2])).le
  have h₂ : 0 ≤ small z σ 2 := by
    change 0 ≤ nu z (yRoot z) - 3/2*σ
    linarith only [ht,hs.2]
  have h₀ : 94/100 ≤ small z σ 0 := by
    change 94/100 ≤ lam1 z (yRoot z)+lam2 z (yRoot z)+11/20*σ
    linarith only [hl,hs.1]
  constructor
  · intro i
    fin_cases i
    · exact le_trans (by norm_num) h₀
    · change 0 ≤ nu z (yRoot z)+29/20*σ
      linarith only [ht,hs.1]
    · exact h₂
    · change 0 ≤ eta z (yRoot z) - 11/50*σ
      linarith only [he,hs.2]
    · change 0 ≤ eta z (yRoot z) + legA z * (29/20) * σ
      exact add_nonneg (by linarith only [he]) (mul_nonneg (mul_nonneg ha (by norm_num)) hs.1)
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg ha h₂))
    apply le_trans _ h₀
    change eta z (yRoot z) - 11/50*σ ≤ _
    linarith only [he',hs.1]

end Bellman.RightPilot
