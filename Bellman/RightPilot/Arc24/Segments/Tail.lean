import Bellman.RightPilot.Arc24.Segments.Projections
import Bellman.RightPilot.Arc24.Segments.Front
import Bellman.RightPilot.Arc24.Segments.Cells

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Segments
open Arc25 Frame Band

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

def vTerm := vFormula * Length.denominator⁻¹
def ellTerm := ellFormula * Length.denominator⁻¹
def toArc := coeff 0 - Length.signed * coeff 1 - ellTerm * coeff 2 + vTerm * coeff 3
def fromArc := coeff 4 + vTerm * coeff 5

theorem lengths_eval {z χ r v h ℓ : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hd : 0 < Length.den z χ r) (hx : configuration z χ r (v,h,ℓ)) :
    vTerm.eval ![z,χ,r,0] = v ∧ Length.signed.eval ![z,χ,r,0] = h ∧
      ellTerm.eval ![z,χ,r,0] = ℓ := by
  rw [Frame.den_eq hz hr] at hd
  unfold configuration at hx
  dsimp only at hx
  refine ⟨?_,?_,?_⟩
  · change vFormula.eval ![z,χ,r,0] * (Length.denominator.eval ![z,χ,r,0])⁻¹ = v
    rw [v_eval hz hr, Length.denominator_eval, Frame.den_eq hz hr, ← Linear.v_equation hx,
      ← div_eq_mul_inv, div_eq_iff hd.ne']
  · rw [Length.signed_eval,Length.value,Frame.num_eq hz hr, Frame.den_eq hz hr,
      ← Linear.length_equation hx, ← div_eq_mul_inv, div_eq_iff hd.ne']
  · change ellFormula.eval ![z,χ,r,0] * (Length.denominator.eval ![z,χ,r,0])⁻¹ = ℓ
    rw [ell_eval hz hr, Length.denominator_eval, Frame.den_eq hz hr, ← Linear.ell_equation hx,
      ← div_eq_mul_inv, div_eq_iff hd.ne']

theorem eval_tail {z χ r v h ℓ : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hd : 0 < Length.den z χ r) (hx : configuration z χ r (v,h,ℓ)) :
    toArc.eval ![z,χ,r,0] = tailR z χ r v h ℓ ∧ fromArc.eval ![z,χ,r,0] = tailS z χ r v := by
  obtain ⟨hv,hh,he⟩ := lengths_eval hz hr hd hx
  have hc (i : Fin 6) : (coeff i).eval ![z,χ,r,0] = projected z χ r i := coeff_eval hz hr i
  rw [tailR_eq,tailS_eq]
  constructor
  · change (coeff 0).eval ![z,χ,r,0] - Length.signed.eval ![z,χ,r,0] * (coeff 1).eval ![z,χ,r,0]
        - ellTerm.eval ![z,χ,r,0] * (coeff 2).eval ![z,χ,r,0]
        + vTerm.eval ![z,χ,r,0] * (coeff 3).eval ![z,χ,r,0] = _
    rw [hv,he,hh,hc,hc,hc,hc]
  · change (coeff 4).eval ![z,χ,r,0] + vTerm.eval ![z,χ,r,0] * (coeff 5).eval ![z,χ,r,0] = _
    rw [hv,hc,hc]

def good (c : Cell) := posOn c toArc && posOn c fromArc

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : cells.all good = true := by decide +kernel

/-- Both tangent distances are strictly positive for all original
solutions in the certified interval, including the zero-length event. -/
theorem tail_positive {z v h ℓ : ℝ} (hz : z ∈ interval) (hx : fits z (v,h,ℓ)) :
    0 < tailR z (selected z 0) (selected z 1) v h ℓ ∧
    0 < tailS z (selected z 0) (selected z 1) v := by
  obtain ⟨c,hc,ht,hm⟩ := cover hz
  have g := List.all_eq_true.mp checked c hc
  simp only [good, Bool.and_eq_true] at g
  obtain ⟨a,b⟩ := g
  obtain ⟨hz₀,hr⟩ := ranges hz
  have hu := eval_tail hz₀ hr (den_pos hz) (v := v) (h := h) (ℓ := ℓ) hx
  rw [← hu.1, ← hu.2]
  exact ⟨posOn_sound a hz ht hm,posOn_sound b hz ht hm⟩

end Bellman.RightPilot.Arc24.Segments
