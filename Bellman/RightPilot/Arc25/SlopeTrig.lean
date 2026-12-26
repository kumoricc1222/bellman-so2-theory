import Bellman.RightPilot.Arc25.SlopeBox
import Bellman.RightPilot.Arc25.GeometryBox

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
namespace SlopeBox
variable {ι : Type} [Fintype ι] {x y : ι → ℝ} {u v : ℝ} {a : SlopeBox ι}

def sin (a : SlopeBox ι) : SlopeBox ι :=
  ⟨GeoBox.srBox a.val, fun i => (a.slope i).mul (GeoBox.crBox a.val)⟩
def cos (a : SlopeBox ι) : SlopeBox ι :=
  ⟨GeoBox.crBox a.val, fun i =>
    (GridInterval.point 0).sub ((a.slope i).mul (GeoBox.srBox a.val))⟩

private theorem between (h : a.Encloses x y u v) {t : ℝ} (ht : t ∈ uIcc u v) :
    a.val.Contains t := by
  obtain ⟨hu,hv,_⟩ := h
  rw [GridInterval.contains_iff] at hu hv ⊢
  rcases mem_uIcc.mp ht with h | h
  · exact ⟨hu.1.trans h.1, h.2.trans hv.2⟩
  · exact ⟨hv.1.trans h.1, h.2.trans hu.2⟩

theorem sin_sound (h : a.Encloses x y u v)
    (hl : 0 ≤ a.val.lo) (hh : a.val.hi ≤ GridInterval.scale) :
    (sin a).Encloses x y (Real.sin u) (Real.sin v) := by
  obtain ⟨t,ht,he⟩ := sin_secant u v
  have hb := (GeoBox.trig_sound (between h ht) hl hh)
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  refine ⟨(GeoBox.trig_sound hu hl hh).2, (GeoBox.trig_sound hv hl hh).2,
    fun i => d i * Real.cos t, ?_, fun i => GridInterval.mul_sound (hD i) hb.1⟩
  unfold Secant at *
  rw [he, hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem cos_sound (h : a.Encloses x y u v)
    (hl : 0 ≤ a.val.lo) (hh : a.val.hi ≤ GridInterval.scale) :
    (cos a).Encloses x y (Real.cos u) (Real.cos v) := by
  obtain ⟨t,ht,he⟩ := cos_secant u v
  have hb := (GeoBox.trig_sound (between h ht) hl hh)
  obtain ⟨hu,hv,d,hd,hD⟩ := h
  refine ⟨(GeoBox.trig_sound hu hl hh).1, (GeoBox.trig_sound hv hl hh).1,
    fun i => -(d i * Real.sin t), ?_, ?_⟩
  · unfold Secant at *
    rw [he, hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i
    have hz : (GridInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using GridInterval.point_sound 0
    simpa [cos] using GridInterval.sub_sound hz (GridInterval.mul_sound (hD i) hb.2)

private theorem positive {B : GridInterval} {r : ℝ} (hr : B.Contains r)
    (hb : 0 < B.lo) : 0 < r := by
  have hh := (GridInterval.contains_iff.mp hr).1
  exact (div_pos (by exact_mod_cast hb : (0:ℝ) < B.lo) GridInterval.grid_positive).trans_le hh

theorem inv_checked (h : a.Encloses x y u v)
    (hc : decide (0 < a.val.lo) = true) : (inv a).Encloses x y u⁻¹ v⁻¹ := by
  have hp : 0 < a.val.lo := of_decide_eq_true hc
  exact inv_sound h hp (positive h.1 hp) (positive h.2.1 hp)

theorem sqrt_checked (h : a.Encloses x y u v)
    (hc : GridInterval.sqrtCheck a.val a.val.sqrt = true)
    (hp : 0 < a.val.lo)
    (hs : 0 < (a.val.sqrt.add a.val.sqrt).lo) :
    (sqrt a).Encloses x y (Real.sqrt u) (Real.sqrt v) :=
  sqrt_sound h hc hs (positive h.1 hp) (positive h.2.1 hp)

end SlopeBox
end Bellman.RightPilot.Arc25
