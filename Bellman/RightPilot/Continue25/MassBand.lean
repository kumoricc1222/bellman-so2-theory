import Bellman.RightPilot.Continue25.MassLocal

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.MassBand
open Bellman.RightPilot.Arc25
open Bellman.RightPilot.Arc25.Atlas
noncomputable section

theorem join {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (L : MonotoneOn f (Icc a b)) (R : MonotoneOn f (Icc b d)) :
    MonotoneOn f (Icc a d) := by
  intro x hx y hy h
  rcases le_total y b with h₁|h₁
  · exact L ⟨hx.1,h.trans h₁⟩ ⟨hy.1,h₁⟩ h
  rcases le_total x b with h₂|h₂
  · exact (L ⟨hx.1,h₂⟩ ⟨hab,le_rfl⟩ h₂).trans (R ⟨le_rfl,hbd⟩ ⟨h₁,hy.2⟩ h₁)
  · exact R ⟨h₂,hx.2⟩ ⟨h₁,hy.2⟩ h

theorem band {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ cells) (hQ : RootSlope.slopeCheck c Q = some true)
    (hs : Comparison.speedCheck c = some true) (had : MassLocal.adjustedCheck c = some true)
    (hr : MassLocal.radiusCheck c = true)
    (hl : MassLocal.lowerCheck c = true) (hw : windowCheck c = true)
    {a b : ℝ} (ha : 21/100 ≤ a) (hb : b ≤ 119/500)
    (hsub : ∀ z ∈ Icc a b, c.Z.Contains z) :
    MonotoneOn (fun z => -(mass z (Gap.P z) (Gap.r z) (Gap.s z)) - z/100) (Icc a b) := by
  intro z hz w hw' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have he := MassLocal.cell_secant hc hQ hs had hr hl hw (hsub z hz) (hsub w hw')
    (ha.trans hz.1) h (hw'.2.trans hb)
  dsimp
  linarith only [he]

end
end Bellman.RightPilot.Continue25.MassBand
