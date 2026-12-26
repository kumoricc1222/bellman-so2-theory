import Bellman.RightPilot.Arc25.EndpointBounds
import Bellman.RightPilot.Arc25.Gap

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas
open Comparison

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

/-- An upper bound on the selected normalized arc mass at one parameter.
The narrow cell is checked independently, then identified inside its parent. -/
private theorem mass_point {z : ℝ} {c parent : Cell} (hp : parent ∈ cells)
    (hh : nested c.Z parent.Z ∧ nested c.P parent.P ∧
      nested c.Q parent.Q ∧ nested c.R parent.R)
    (hu : c.UniqueRoot) (ha : c.admissible) (hz : c.Z.Contains z)
    (ht : z ∈ Ioo (0:ℝ) (1/2)) (q L : ℚ) (hq : 0 ≤ (q:ℝ)) (hL : 0 ≤ (L:ℝ))
    (hr : (q:ℝ)^2 ≤ (1-z)*z)
    (hj : (enclose false ![c.Z,c.P,c.Q,c.R]).any
      (fun j => decide (j.rational.hi < q*L)) = true) :
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < (L:ℝ) := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := hu z hz
  have hb : parent.Contains z (x 0) (x 1) (x 2) :=
    ⟨nested_mem hh.1 hx.1,nested_mem hh.2.1 hx.2.1,
      nested_mem hh.2.2.1 hx.2.2.1,nested_mem hh.2.2.2 hx.2.2.2⟩
  have e : selected z = x := selected_eq ⟨⟨parent,hp,hb⟩,he⟩
  have hz1 : z < 1 := by linarith only [ht.2]
  have hrad : 0 < S28.radius z := mul_pos (legA_pos hz1) (legB_pos ht.1)
  have hl : (q:ℝ) ≤ S28.radius z := by
    apply (sq_le_sq₀ hq hrad.le).mp
    rw [S28.radius,mul_pow,legA_sq hz1.le,legB_sq ht.1.le]
    exact hr
  have hr' : x 2 ∈ Icc (0:ℝ) 1 :=
    (ha.range (x := x) hz ((Cell.domain_coords hz).mpr hx)).2
  have hv : ∀ i, (![c.Z,c.P,c.Q,c.R] i : GridInterval).Contains
      (![z,x 0,x 1,x 2] i) := by
    intro i
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2
  have hh' := (sandwich (p := x 0) (q := x 1) ht hr').2
  apply lt_of_mul_lt_mul_left _ hrad.le
  change total z (selected z 0) (selected z 1) (selected z 2) < _
  rw [e]
  cases h : enclose false ![c.Z,c.P,c.Q,c.R] with
  | none => simp [h] at hj
  | some j =>
    simp only [h,Option.any_some,decide_eq_true_eq] at hj
    have hc := (Rat.cast_lt (K := ℝ)).mpr hj
    rw [Rat.cast_mul] at hc
    exact ((hh'.trans (enclose_sound hv h).2).trans_lt hc).trans_le
      (mul_le_mul_of_nonneg_right hl hL)

def priceCell0 : Cell :=
  ⟨⟨23700000000000,23700000000000⟩,⟨-71931973422336,-71931971422336⟩,
    ⟨-22498307551876,-22498305551876⟩,⟨11553914728891,11553916728891⟩⟩

theorem priceCap0 :
    let z : ℝ := 237/1000
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < 2097808/1000000 := by
  have hu : priceCell0.UniqueRoot :=
    Cell.rootCheck_sound (Q := pre138) (by decide +kernel)
  have hp : cell138 ∈ cells :=
    List.mem_iff_getElem.mpr ⟨138,by decide,rfl⟩
  have h := mass_point (z := 237/1000) hp (c := priceCell0)
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [priceCell0,GridInterval.scale])
    (by norm_num) (425242283880/1000000000000) (2097808/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

def priceCell32 : Cell :=
  ⟨⟨23731500000000,23731500000000⟩,⟨-71921612849136,-71921610849136⟩,
    ⟨-22485998801081,-22485996801081⟩,⟨11497057718591,11497059718591⟩⟩

theorem priceCap32 :
    let z : ℝ := 47463/200000
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < 2097529/1000000 := by
  have hu : priceCell32.UniqueRoot :=
    Cell.rootCheck_sound (Q := pre139) (by decide +kernel)
  have hp : cell139 ∈ cells :=
    List.mem_iff_getElem.mpr ⟨139,by decide,rfl⟩
  have h := mass_point (z := 47463/200000) hp (c := priceCell32)
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [priceCell32,GridInterval.scale])
    (by norm_num) (425436941008/1000000000000) (2097529/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

def priceCell65 : Cell :=
  ⟨⟨23764500000000,23764500000000⟩,⟨-71910739357189,-71910737357189⟩,
    ⟨-22473020182394,-22473018182394⟩,⟨11437569817878,11437571817878⟩⟩

theorem priceCap65 :
    let z : ℝ := 47529/200000
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < 2097237/1000000 := by
  have hu : priceCell65.UniqueRoot :=
    Cell.rootCheck_sound (Q := pre140) (by decide +kernel)
  have hp : cell140 ∈ cells :=
    List.mem_iff_getElem.mpr ⟨140,by decide,rfl⟩
  have h := mass_point (z := 47529/200000) hp (c := priceCell65)
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [priceCell65,GridInterval.scale])
    (by norm_num) (425640522007/1000000000000) (2097237/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

def priceCell99 : Cell :=
  ⟨⟨23798500000000,23798500000000⟩,⟨-71899515297520,-71899513297520⟩,
    ⟨-22459558751176,-22459556751176⟩,⟨11376361294280,11376363294280⟩⟩

theorem priceCap99 :
    let z : ℝ := 47597/200000
    mass z (Gap.P z) (Gap.r z) (Gap.s z) < 2096940/1000000 := by
  have hu : priceCell99.UniqueRoot :=
    Cell.rootCheck_sound (Q := pre140) (by decide +kernel)
  have hp : cell140 ∈ cells :=
    List.mem_iff_getElem.mpr ⟨140,by decide,rfl⟩
  have h := mass_point (z := 47597/200000) hp (c := priceCell99)
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [priceCell99,GridInterval.scale])
    (by norm_num) (425849902870/1000000000000) (2096940/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

end Bellman.RightPilot.Arc25.Atlas
