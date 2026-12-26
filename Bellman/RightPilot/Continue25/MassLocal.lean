import Bellman.RightPilot.Arc25.MassSlope
import Bellman.RightPilot.Arc25.SharedProfiles
import Bellman.RightPilot.Continue25.MassAngle

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
noncomputable section
namespace MassLocal
open Bellman.RightPilot.Arc25 Bellman.RightPilot.Arc25.Atlas
open Bellman.RightPilot.Arc25.Comparison Bellman.RightPilot.Arc25.RootSlope
open Bellman.RightPilot.Arc25.MassSlope

private theorem root_data {c : Cell} (hc : c ∈ Atlas.cells)
    {z : ℝ} (hz : c.Z.Contains z) :
    selected z ∈ c.domain ∧ system z (selected z) = 0 := by
  obtain ⟨hm,hr⟩ := Atlas.selected_mem hc hz
  have hx := (Cell.domain_coords hz).mpr hm
  obtain ⟨hz',hr'⟩ := (checked_runs c hc).1.range hz hx
  exact ⟨hx,(scalar_iff hz' hr').mpr hr⟩

private theorem radius_bounds {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    0 < S28.radius z ∧ S28.radius z ≤ 426/1000 ∧ (S28.radius z)^2 = z*(1-z) := by
  have hz : 0 < z := by linarith only [lo]
  have hz' : z < 1 := by linarith only [hi]
  have hp : 0 < S28.radius z := mul_pos (legA_pos hz') (legB_pos hz)
  have he : (S28.radius z)^2 = z*(1-z) := by
    rw [S28.radius,mul_pow,legA_sq hz'.le,legB_sq hz.le]
    ring
  refine ⟨hp,?_,he⟩
  nlinarith only [he,hp, mul_nonneg (sub_nonneg.mpr hi)
    (show 0 ≤ 1-z-(119/500:ℝ) by linarith only [hi])]

private theorem radius_secant {z w b k : ℝ} (lo : 21/100 ≤ z) (h : z ≤ w)
    (hwb : w ≤ b) (hi : b ≤ 119/500) (hk : 0 ≤ k)
    (hb : 4*k^2*b*(1-b) ≤ (1-2*b)^2) :
    k*(w-z) ≤ S28.radius w - S28.radius z := by
  obtain ⟨hp,_,he⟩ := radius_bounds lo ((h.trans hwb).trans hi)
  obtain ⟨hq,_,hf⟩ := radius_bounds (lo.trans h) (hwb.trans hi)
  obtain ⟨hr,_,hg⟩ := radius_bounds ((lo.trans h).trans hwb) hi
  have hzp : S28.radius z ≤ S28.radius b := by
    nlinarith only [he,hg,hp,hr, mul_nonneg
      (sub_nonneg.mpr (h.trans hwb))
      (show 0 ≤ 1-b-z by linarith only [hi,h,hwb])]
  have hwp : S28.radius w ≤ S28.radius b := by
    nlinarith only [hf,hg,hq,hr, mul_nonneg
      (sub_nonneg.mpr hwb) (show 0 ≤ 1-b-w by linarith only [hi,hwb])]
  have hsq : (2*k*S28.radius b)^2 ≤ (1-2*b)^2 := by
    calc
      _ = 4*k^2*(S28.radius b)^2 := by ring
      _ = 4*k^2*b*(1-b) := by rw [hg]; ring
      _ ≤ _ := hb
  have hlin : 2*k*S28.radius b ≤ 1-2*b :=
    (sq_le_sq₀ (by positivity) (by linarith only [hi])).mp hsq
  have hh : (S28.radius w-S28.radius z)*(S28.radius w+S28.radius z) =
      (w-z)*(1-w-z) := by nlinarith only [he,hf]
  have hc : k*(S28.radius w+S28.radius z) ≤ 1-w-z := by
    have := mul_le_mul_of_nonneg_left (add_le_add hwp hzp) hk
    linarith only [this,hlin,h,hwb]
  apply (mul_le_mul_iff_of_pos_right (add_pos hq hp)).mp
  rw [hh]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h)]


private theorem cell_args {c : Cell} (hc : c ∈ Atlas.cells)
    {z : ℝ} (hz : c.Z.Contains z) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ selected z 2 ∈ Icc (0:ℝ) 1 := by
  have hx := (selected_mem hc hz).1
  exact (checked_runs c hc).1.range hz ((Cell.domain_coords hz).mpr hx)

private theorem angle_window {c : Cell} (hc : c ∈ Atlas.cells)
    {z : ℝ} (hz : c.Z.Contains z) (hw : windowCheck c = true) :
    0 ≤ endAngle z (selected z 2) ∧ endAngle z (selected z 2) < gamma25 ∧
      gamma25 < selected z 2 := by
  have hx := (selected_mem hc hz).1
  obtain ⟨ht,hr⟩ := cell_args hc hz
  have hv := List.all_eq_true.mp Atlas.checked c hc
  simp only [Cell.check, Cell.basic, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact window_sound hx ht hr hv.1.2 hw

/-- Compare the lower enclosure of physical length with the squared
upper radius on the cell. This avoids a uniform length floor. -/
def lowerCheck (c : Cell) : Bool :=
  (Comparison.enclose true ![c.Z,c.P,c.Q,c.R]).any fun j =>
    decide (0 ≤ j.rational.lo ∧ c.Z.rational.hi ≤ 1/2 ∧
      (83/40:ℚ)^2 * c.Z.rational.hi * (1-c.Z.rational.hi) ≤ j.rational.lo^2)

def kVal (c : Cell) : ℚ := 61/100 + (7/2)*(119/500-c.Z.rational.hi)

def radiusCheck (c : Cell) : Bool :=
  decide (21/100 ≤ c.Z.rational.hi ∧ c.Z.rational.hi ≤ 119/500 ∧
    0 ≤ kVal c ∧ 4*(kVal c)^2*c.Z.rational.hi*(1-c.Z.rational.hi) ≤
      (1-2*c.Z.rational.hi)^2)

def adjustedCheck (c : Cell) : Option Bool := do
  let j ← Comparison.speed c MassSlope.adjusted
  return decide (j.rational.hi ≤ (83/40)*kVal c - 1/50 - 426/100000)

private theorem mass_low {c : Cell} (hc : c ∈ Atlas.cells) (hl : lowerCheck c = true)
    {z : ℝ} (hz : c.Z.Contains z) (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    (83/40:ℝ) ≤ mass z (Gap.P z) (Gap.r z) (Gap.s z) := by
  obtain ⟨ht,hr⟩ := cell_args hc hz
  obtain ⟨hm,_⟩ := selected_mem hc hz
  have hv : ∀ i, (![c.Z,c.P,c.Q,c.R] i : GridInterval).Contains
      (![z,selected z 0,selected z 1,selected z 2] i) := by
    intro i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2
  have hs := (sandwich (p := selected z 0) (q := selected z 1) ht hr).1
  unfold lowerCheck at hl
  cases hj : Comparison.enclose true ![c.Z,c.P,c.Q,c.R] with
  | none => simp [hj] at hl
  | some j =>
    simp only [hj, Option.any_some, decide_eq_true_eq] at hl
    have h0 : (0:ℝ) ≤ j.rational.lo := by exact_mod_cast hl.1
    have h1 : (c.Z.rational.hi:ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hl.2.1
    have h2 : (83/40:ℝ)^2 * (c.Z.rational.hi:ℝ) * (1-(c.Z.rational.hi:ℝ)) ≤
        (j.rational.lo:ℝ)^2 := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hl.2.2
      push_cast at hh
      exact hh
    have hz' : z ≤ (c.Z.rational.hi:ℝ) := by exact hz.2
    have hj' : (j.rational.lo:ℝ) ≤ total z (selected z 0) (selected z 1) (selected z 2) :=
      (enclose_sound hv hj).1.trans hs
    obtain ⟨hp,_,he⟩ := radius_bounds lo hi
    have hprod : z*(1-z) ≤ (c.Z.rational.hi:ℝ)*(1-(c.Z.rational.hi:ℝ)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz')
        (show 0 ≤ 1-(c.Z.rational.hi:ℝ)-z by linarith only [h1,hz'])]
    have hsq : ((83/40:ℝ)*S28.radius z)^2 ≤ (j.rational.lo:ℝ)^2 := by
      nlinarith only [he,hprod,h2]
    have hle : (83/40:ℝ)*S28.radius z ≤ (j.rational.lo:ℝ) :=
      (sq_le_sq₀ (by positivity) h0).mp hsq
    change (j.rational.lo:ℝ) ≤ S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) at hj'
    nlinarith only [hle,hj',hp]
theorem cell_secant {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ Atlas.cells) (hQ : RootSlope.slopeCheck c Q = some true)
    (hs : Comparison.speedCheck c = some true) (had : adjustedCheck c = some true)
    (hRad : radiusCheck c = true)
    (hl : lowerCheck c = true) (hwin : windowCheck c = true) {z w : ℝ} (hz : c.Z.Contains z) (hw : c.Z.Contains w)
    (lo : 21/100 ≤ z) (h : z < w) (hi : w ≤ 119/500) :
    mass w (Gap.P w) (Gap.r w) (Gap.s w) - mass z (Gap.P z) (Gap.r z) (Gap.s z) ≤
      -(1/100:ℝ)*(w-z) := by
  obtain ⟨hx,hx'⟩ := root_data hc hz
  obtain ⟨hy,hy'⟩ := root_data hc hw
  have hv := same_cell hQ hw hz hy hx hy' hx'
  have hp := sub_pos.mpr h
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  change |selected w 0-selected z 0| ≤ ((1:ℚ):ℝ)*|w-z| at h₀
  change |selected w 1-selected z 1| ≤ ((2:ℚ):ℝ)*|w-z| at h₁
  change |selected w 2-selected z 2| ≤ ((17/5:ℚ):ℝ)*|w-z| at h₂
  norm_num [abs_of_pos hp] at h₀ h₁ h₂
  obtain ⟨_,hd⟩ := speed_result (checked_runs c hc).1 hs h
    (Atlas.selected_mem hc hz).1 (Atlas.selected_mem hc hw).1 h₀ h₁ h₂
  obtain ⟨hz',hr⟩ := cell_args hc hz
  obtain ⟨hw',hr'⟩ := cell_args hc hw
  have hez : system z ![selected z 0,selected z 1,selected z 2] = 0 := by
    simpa [system] using hx'
  have hew : system w ![selected w 0,selected w 1,selected w 2] = 0 := by
    simpa [system] using hy'
  unfold radiusCheck at hRad
  simp only [decide_eq_true_eq] at hRad
  have hk : (0:ℝ) ≤ (kVal c:ℝ) := by exact_mod_cast hRad.2.2.1
  have hb : (c.Z.rational.hi:ℝ) ≤ 119/500 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hRad.2.1
  have hrad : 4*(kVal c:ℝ)^2*(c.Z.rational.hi:ℝ)*(1-(c.Z.rational.hi:ℝ)) ≤
      (1-2*(c.Z.rational.hi:ℝ))^2 := by
    exact_mod_cast hRad.2.2.2
  unfold adjustedCheck at had
  cases hj : Comparison.speed c adjusted with
  | none => simp [hj] at had
  | some j =>
    have hj₀ : j.rational.hi ≤ (83/40)*kVal c - 1/50 - 426/100000 := by
      simpa [adjustedCheck,hj] using had
    have hj' : (j.hi:ℝ)/(GridInterval.scale:ℝ) ≤
        (83/40)*(kVal c:ℝ) - 1/50 - 426/100000 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hj₀
      push_cast at h'
      simpa [GridInterval.rational] using h'
    have hu := speed_sound h (Atlas.selected_mem hc hz).1 (Atlas.selected_mem hc hw).1
      h₀ h₁ h₂ hj
    rw [adjusted_root hw' hr' hew, adjusted_root hz' hr hez] at hu
    have hu' : Comparison.corrected w (selected w 0) (selected w 1) (selected w 2) -
        Comparison.corrected z (selected z 0) (selected z 1) (selected z 2) ≤
        ((83/40:ℝ)*(kVal c:ℝ)-1/50-426/100000)*(w-z) :=
      (div_le_iff₀ hp).mp ((GridInterval.contains_iff.mp hu).2.trans hj')
    have ez := angle_window hc hz hwin
    have ew := angle_window hc hw hwin
    have ha := MassAngle.weighted_angle_error lo h.le hi
      (s := Gap.s z) (t := Gap.s w)
      ⟨ez.1,ez.2.1.le⟩ ⟨ew.1,ew.2.1.le⟩ (by rw [abs_sub_comm]; exact hd)
    have hL : S28.radius w * mass w (Gap.P w) (Gap.r w) (Gap.s w) -
        S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) ≤
          ((83/40:ℝ)*(kVal c:ℝ)-426/100000)*(w-z) := by
      change Comparison.corrected w _ _ _ - Comparison.corrected z _ _ _ ≤ _ at hu'
      unfold Comparison.corrected at hu'
      change (S28.radius w * _ + legB w * (Gap.s w-Real.sin (Gap.s w))) -
        (S28.radius z * _ + legB z * (Gap.s z-Real.sin (Gap.s z))) ≤ _ at hu'
      change S28.radius w * mass w (Gap.P w) (Gap.r w) (Gap.s w) + _ -
        (S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) + _) ≤ _ at hu'
      nlinarith only [hu',(abs_le.mp ha).1]
    have hm := mass_low hc hl hz lo (h.le.trans hi)
    have hR := radius_secant lo h.le (show w ≤ (c.Z.rational.hi:ℝ) by exact hw.2) hb hk hrad
    obtain ⟨hp',hp'',_⟩ := radius_bounds (lo.trans h.le) hi
    have hh := mul_le_mul_of_nonneg_right hR (show 0 ≤ mass z (Gap.P z) (Gap.r z) (Gap.s z) by linarith)
    have hh' := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (kVal c:ℝ)*(w-z) by positivity)
    have hh'' := mul_le_mul_of_nonneg_right hp'' (show 0 ≤ (1/100:ℝ)*(w-z) by positivity)
    by_contra hn
    have hn' := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp'
    nlinarith only [hL,hh,hh',hh'',hn',hp]


end MassLocal
end
end Bellman.RightPilot.Continue25
