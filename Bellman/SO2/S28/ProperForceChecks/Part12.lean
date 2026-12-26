import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart12_0 : ProperRow.properForceCheck ⟨377900, 378700, 393669743604, 399729429856, -411221648853, -404620294349, -403518923632, -393562884308⟩ = true := by decide +kernel
private theorem cellPart12_1 : ProperRow.properForceCheck ⟨378700, 379500, 392093673694, 398142620585, -409491173023, -402906408932, -404324968730, -394386715924⟩ = true := by decide +kernel
private theorem cellPart12_2 : ProperRow.properForceCheck ⟨379500, 380300, 390522770980, 396561062488, -407767716107, -401199387484, -405127916155, -395207281488⟩ = true := by decide +kernel
private theorem cellPart12_3 : ProperRow.properForceCheck ⟨380300, 381300, 388015010014, 395548155873, -406664604631, -398476885735, -407251453559, -394874866621⟩ = true := by decide +kernel

theorem properTailGroup11 : properRows11.all ProperRow.properForceCheck = true := by
  simp only [properRows11,List.all_cons,List.all_nil,cellPart12_0,cellPart12_1,cellPart12_2,cellPart12_3,Bool.and_self]

end Bellman.SO2.S28
