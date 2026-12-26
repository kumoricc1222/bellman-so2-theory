import Bellman.RightPilot.Arc25.SmallDerivativeLower
import Bellman.RightPilot.Arc25.SmallDerivativeCheck0
import Bellman.RightPilot.Arc25.SmallDerivativeCheck1
import Bellman.RightPilot.Arc25.SmallDerivativeCheck2
import Bellman.RightPilot.Arc25.SmallDerivativeCheck3
import Bellman.RightPilot.Arc25.SmallCoefficientBounds

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.RightPilot.Arc25.SmallCoefficients
namespace Bellman.RightPilot.Arc25.SmallCritical

theorem coeff_all : ∀ q, CoeffOK q := by
  intro q
  fin_cases q
  · exact coeffChecked0
  · exact coeffChecked1
  · exact coeffChecked2
  · exact coeffChecked3

theorem deriv_all : ∀ q, DerivOK q := by
  intro q
  fin_cases q
  · exact derivChecked0
  · exact derivChecked1
  · exact derivChecked2
  · exact derivChecked3

theorem tight_bounds {z : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500)) :
    lam1 z (yRoot z)+lam2 z (yRoot z) ∈ Icc (92425/100000:ℝ) (93491/100000) ∧
    nu z (yRoot z) ∈ Icc (58084/100000:ℝ) (58728/100000) ∧
    eta z (yRoot z) ∈ Icc (48422/100000:ℝ) (48738/100000) :=
  tight_bounds_of_checks checked coeff_all hz

theorem critical_bounds {z σ : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ critical, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 :=
  critical_bounds_of_checks checked coeff_all deriv_all a b hs

end Bellman.RightPilot.Arc25.SmallCritical
