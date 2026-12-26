import Bellman.RightPilot.Arc25.Curve
import Bellman.SO2.Approximation
import Bellman.SO2.SupportOrder
import Bellman.SO2.WeakMarkedBoundary

open Bellman.SO2 Set
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def coordinates (z : ℝ) (v : ℂ) := frame z ((S28.radius z)⁻¹ • v)

theorem frame_twice {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (v : ℂ) :
    frame z (frame z v) = v := by
  let b : ℂ := ⟨legB z,legA z⟩
  have h : b * conj b = 1 := by
    apply Complex.ext
    · simp [b,Complex.mul_re]
      nlinarith only [legs_sq hz.1 hz.2]
    · simp [b,Complex.mul_im]; ring
  change b * conj (b * conj v) = v
  rw [map_mul,starRingEnd_self_apply,← mul_assoc,h,one_mul]

theorem restore {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (v : ℂ) :
    physical z (coordinates z v) = v := by
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  rw [physical,coordinates,frame_twice ⟨hz.1.le,hz.2.le⟩,smul_inv_smul₀ hr.ne']

theorem chain_sum {xs : List ℂ} (hne : xs ≠ []) :
    chainLength xs = ∑ j ∈ Finset.range (xs.length-1), ‖xs.getD (j+1) 0-xs.getD j 0‖ := by
  have hl : 0 < xs.length := List.length_pos_iff.mpr hne
  have hxs : xs = (List.range ((xs.length-1)+1)).map (fun i => xs.getD i 0) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,Option.getD_some]
  conv_lhs => rw [hxs]
  rw [chainLength_range_map]

theorem at_index {xs : List ℂ} {v : ℂ} (h : v ∈ xs) : xs.getD (xs.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length h)]
  exact List.getElem_idxOf (List.idxOf_lt_length h)

/-- Extend an already chosen finite mark schedule with a maximum in
every additional direction. The choices need not be unique. -/
theorem max_point {xs : List ℂ} (hne : xs ≠ []) (u : ℂ) :
    ∃ x ∈ xs, SupportsOn {y | y ∈ xs} u x := by
  haveI : Nonempty (Fin xs.length) := ⟨⟨0,List.length_pos_iff.mpr hne⟩⟩
  obtain ⟨i,hi⟩ := exists_maxAt xs.get u
  refine ⟨xs.get i,List.get_mem _ _,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.get_of_mem (show x ∈ xs from hx)
  exact hi j

end
end Bellman.RightPilot.Arc25.Gap
