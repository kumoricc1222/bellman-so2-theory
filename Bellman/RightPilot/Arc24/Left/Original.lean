import Bellman.RightPilot.Arc24.Left.Signs
import Bellman.RightPilot.Arc24.Physical
import Bellman.RightPilot.Arc24.Unit

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Left
open Arc25 Continue25.Contact

noncomputable section

theorem ranges {z : ℝ} (hz : z ∈ interval) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ selected z 1 ∈ Icc (0:ℝ) 1 := by
  have h := Cell.domain_iff.mp (spec hz).1
  have hr := GridInterval.contains_iff.mp (h 1)
  norm_num [cell, Cell.sides, GridInterval.scale] at hr
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩,
    ⟨by linarith only [hr.1], by linarith only [hr.2]⟩⟩

def fits (z : ℝ) := configuration z (selected z 0) (selected z 1)

theorem unique_lengths {z : ℝ} (hz : z ∈ interval) : ∃! x, fits z x := by
  obtain ⟨hz',hr⟩ := ranges hz
  have hd := (den_pos hz).ne'
  unfold denominator at hd
  rw [Frame.den_eq hz' hr] at hd
  exact Linear.existsUnique_solves hd

theorem length_of_fits {z : ℝ} (hz : z ∈ interval) {x : ℝ × ℝ × ℝ}
    (hx : fits z x) : x.2.1 = signedLength z := by
  obtain ⟨hz',hr⟩ := ranges hz
  rw [length_eq, eq_div_iff (den_pos hz).ne']
  unfold numerator denominator
  rw [Frame.num_eq hz' hr, Frame.den_eq hz' hr]
  exact Linear.length_equation hx

/-- The four original scalar contact equations, with signed lengths and a
vertical endpoint coordinate. -/
def original (z : ℝ) (y : (ℝ × ℝ × ℝ) × ℝ) : Prop :=
  contacts z (selected z 0) (selected z 1) y.1 y.2

theorem original_unique {z : ℝ} (hz : z ∈ interval) : ∃! y, original z y := by
  obtain ⟨hz',hr⟩ := ranges hz
  obtain ⟨x,hx,huniq⟩ := unique_lengths hz
  let d := Frame.d₀ z (selected z 1) + x.1*Frame.d₁ z (selected z 1) (Frame.U (selected z 0))
  refine ⟨(x,d),(contacts_iff hz' hr).mpr ⟨hx,rfl⟩,?_⟩
  rintro ⟨w,t⟩ hw
  change contacts z (selected z 0) (selected z 1) w t at hw
  obtain ⟨hw,ht⟩ := (contacts_iff hz' hr).mp hw
  have he := huniq w hw
  subst w
  exact Prod.ext rfl ht

theorem original_h_pos {z : ℝ} (hz : z ∈ interval) {v h ℓ d : ℝ}
    (hc : original z ((v,h,ℓ),d)) : 0 < h := by
  obtain ⟨hz',hr⟩ := ranges hz
  have he : h = signedLength z :=
    length_of_fits hz (x := (v,h,ℓ)) ((contacts_iff hz' hr).mp hc).1
  rw [he]
  exact length_pos hz

end
end Bellman.RightPilot.Arc24.Left
