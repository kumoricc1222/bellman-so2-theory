import Bellman.SO2.S27.ProperLowChecks
import Bellman.SO2.S27.TransferRows.All

namespace Bellman.SO2.S27

set_option maxRecDepth 10000 in
private theorem properLowRows_cover : TransferRows.consecutive (1/4) (51/200) properLowRows = true := by
  decide +kernel

theorem exists_properLowRow (z : Set.Icc (1/4 : ℝ) S28.e27) (h : (z:ℝ) ≤ 51/200) :
    ∃ r ∈ properLowRows, r.Z.Contains (z:ℝ) ∧ r.check = true ∧ properZonotopeCheck r false = true := by
  obtain ⟨r,hr,hz⟩ := TransferRows.consecutive_sound properLowRows_cover
    (by norm_num; exact z.2.1) (by norm_num; exact h) (by norm_num)
  exact ⟨r,hr,hz,List.all_eq_true.mp TransferRows.part0_verified r (List.mem_of_mem_take hr),
    List.all_eq_true.mp properLowRows_checked r hr⟩

end Bellman.SO2.S27
