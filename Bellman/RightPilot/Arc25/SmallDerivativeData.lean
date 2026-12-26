import Bellman.RightPilot.Arc25.SmallCoefficientData
import Bellman.RightPilot.RefinedSmallDerivativeBase

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.SO2.RationalInterval
open Bellman.RightPilot.Scalar Bellman.RightPilot.Arc25.SmallCoefficients
open Bellman.RightPilot.SmallDerivative
namespace Bellman.RightPilot.Arc25.SmallCritical

/-- Ten contiguous root windows use a common derivative enclosure. -/
def slot (q : Fin 4) (i : Fin 10) : Fin 40 := ⟨10*q.val + i.val, by omega⟩

def CL : Fin 4 → RationalInterval :=
  ![⟨92425/100000,92813/100000⟩, ⟨92652/100000,93040/100000⟩,
    ⟨92879/100000,93266/100000⟩, ⟨93105/100000,93491/100000⟩]
def CN : Fin 4 → RationalInterval :=
  ![⟨58508/100000,58728/100000⟩, ⟨58366/100000,58586/100000⟩,
    ⟨58225/100000,58444/100000⟩, ⟨58084/100000,58302/100000⟩]
def CE : Fin 4 → RationalInterval :=
  ![⟨48422/100000,48529/100000⟩, ⟨48492/100000,48599/100000⟩,
    ⟨48562/100000,48669/100000⟩, ⟨48632/100000,48738/100000⟩]

def ZZ : RationalInterval := ⟨237/1000,119/500⟩
def AA : RationalInterval := ⟨87292/100000,87350/100000⟩
def BB : RationalInterval := ⟨48682/100000,48786/100000⟩
def ti (k : Fin 16) : RationalInterval := ⟨k.val/1600, (k.val+1)/1600⟩
def ci (k : Fin 16) : RationalInterval := ⟨1-((ti k).hi)^2/2, 1⟩
def si (k : Fin 16) : RationalInterval := ⟨(ti k).lo-1/4000000, (ti k).hi⟩

def bb (k : Fin 16) : Fin 5 → RationalInterval :=
  ![ZZ, AA, BB, ci k, si k]
def dd : Fin 5 → RationalInterval :=
  ![point (11/20), point (29/20), point (-3/2), point (-11/50), AA.mul (point (29/20))]
def ww (q : Fin 4) (k : Fin 16) : Fin 5 → RationalInterval := fun i =>
  ((![CL q,CN q,CN q,CE q,CE q] : Fin 5 → RationalInterval) i).add
    ((ti k).mul (dd i))

abbrev masks := RefinedSmallDerivativeBase.masks

abbrev CoeffOK (q : Fin 4) := ∀ i : Fin 10,
    let j := slot q i
    Box Scalar.L (Z j) (Y j) (CL q).lo (CL q).hi ∧
    Box nuExpr (Z j) (Y j) (CN q).lo (CN q).hi ∧
    Box etaExpr (Z j) (Y j) (CE q).lo (CE q).hi

abbrev DerivOK (q : Fin 4) := ∀ k : Fin 16, ∀ m ∈ masks,
    (normDerivBound (bb k) (ww q k) dd m).hi < 0

end Bellman.RightPilot.Arc25.SmallCritical
