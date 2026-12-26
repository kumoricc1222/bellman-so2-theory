import Bellman.RightPilot.Arc25.ArcSlope
import Bellman.RightPilot.Arc25.Residual
import Bellman.RightPilot.Arc25.Gap
import Bellman.RightPilot.Arc25.GapGeometry

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

namespace MassSlope

/-- The linear residual correction leaves the value unchanged at a root.
It substantially reduces the enclosure of the total slope. -/
def adjusted : Formula :=
  .add (.add (Comparison.estimate false) (.mul (.lit (3/25)) (residual 1)))
    (.mul (.lit (3/200)) (residual 2))

theorem adjusted_root {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (h : system z ![p,q,r] = 0) :
    adjusted.eval ![z,p,q,r] = Comparison.corrected z p q r := by
  have hf (i : Fin 3) : scalarF z p q r i = 0 := congrFun h i
  simp only [adjusted, Formula.eval, residual_eval, hf, mul_zero, add_zero]
  exact Comparison.corrected_eq hz hr

def speedCheck (c : Cell) : Option Bool := do
  let j ← Comparison.speed c adjusted
  return decide (j.rational.hi ≤ 1241/1000)

def lowerCheck (c : Cell) : Bool :=
  (Comparison.enclose true ![c.Z,c.P,c.Q,c.R]).any
    (fun j => decide (885/1000 ≤ j.rational.lo))

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem speed138 : speedCheck Atlas.cell138 = some true := by decide +kernel
theorem speed139 : speedCheck Atlas.cell139 = some true := by decide +kernel
theorem speed140 : speedCheck Atlas.cell140 = some true := by decide +kernel
theorem lower138 : lowerCheck Atlas.cell138 = true := by decide +kernel
theorem lower139 : lowerCheck Atlas.cell139 = true := by decide +kernel
theorem lower140 : lowerCheck Atlas.cell140 = true := by decide +kernel

open Comparison RootSlope Atlas

private theorem root_data {c : Cell} (hc : c ∈ Atlas.cells)
    {z : ℝ} (hz : c.Z.Contains z) :
    selected z ∈ c.domain ∧ system z (selected z) = 0 := by
  obtain ⟨hm,hr⟩ := Atlas.selected_mem hc hz
  have hx := (Cell.domain_coords hz).mpr hm
  obtain ⟨hz',hr'⟩ := (checked_runs c hc).1.range hz hx
  exact ⟨hx,(scalar_iff hz' hr').mpr hr⟩

private theorem selected_args {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ selected z 2 ∈ Icc (0:ℝ) 1 := by
  have hw := selected_window lo hi
  have hb := shared_angle_bounds lo hi
  exact ⟨⟨by linarith only [lo],by linarith only [hi]⟩,
    ⟨by linarith only [hw.1,hw.2.1,hw.2.2], by linarith only [hb.1]⟩⟩

private theorem length_low {c : Cell} (hc : c ∈ Atlas.cells) (hl : lowerCheck c = true)
    {z : ℝ} (hz : c.Z.Contains z) (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    885/1000 ≤ Atlas.arcLength z := by
  obtain ⟨hm,_⟩ := Atlas.selected_mem hc hz
  have hv : ∀ i, (![c.Z,c.P,c.Q,c.R] i : GridInterval).Contains
      (![z,selected z 0,selected z 1,selected z 2] i) := by
    intro i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2
  obtain ⟨ht,hr⟩ := selected_args lo hi
  have hs := (sandwich (p := selected z 0) (q := selected z 1) ht hr).1
  unfold lowerCheck at hl
  cases h : enclose true ![c.Z,c.P,c.Q,c.R] with
  | none => simp [h] at hl
  | some j =>
    simp only [h, Option.any_some, decide_eq_true_eq] at hl
    have hj : (885/1000:ℝ) ≤ (j.rational.lo:ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hl
      push_cast at h'
      exact h'
    exact (hj.trans (enclose_sound hv h).1).trans hs

private theorem radius_bounds {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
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

private theorem radius_secant {z w : ℝ} (lo : 237/1000 ≤ z) (h : z ≤ w)
    (hi : w ≤ 119/500) : (61/100:ℝ)*(w-z) ≤ S28.radius w - S28.radius z := by
  obtain ⟨hp,hp',he⟩ := radius_bounds lo (h.trans hi)
  obtain ⟨hq,hq',hf⟩ := radius_bounds (lo.trans h) hi
  have hh : (S28.radius w-S28.radius z)*(S28.radius w+S28.radius z) =
      (w-z)*(1-w-z) := by nlinarith only [he,hf]
  have hc : (61/100:ℝ)*(S28.radius w+S28.radius z) ≤ 1-w-z := by
    linarith only [hp',hq',hi,h]
  apply (mul_le_mul_iff_of_pos_right (add_pos hq hp)).mp
  rw [hh]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h)]

private theorem mass_low {c : Cell} (hc : c ∈ Atlas.cells) (hl : lowerCheck c = true)
    {z : ℝ} (hz : c.Z.Contains z) (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    (83/40:ℝ) ≤ mass z (Gap.P z) (Gap.r z) (Gap.s z) := by
  have hL := length_low hc hl hz lo hi
  change 885/1000 ≤ S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) at hL
  obtain ⟨hp,hp',_⟩ := radius_bounds lo hi
  by_contra! hn
  have h₁ := mul_lt_mul_of_pos_left hn hp
  have h₂ := mul_le_mul_of_nonneg_right hp' (by norm_num : (0:ℝ) ≤ 83/40)
  linarith only [hL,h₁,h₂]

private theorem cell_secant {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ Atlas.cells) (hQ : RootSlope.slopeCheck c Q = some true)
    (hs : Comparison.speedCheck c = some true) (had : speedCheck c = some true)
    (hl : lowerCheck c = true) {z w : ℝ} (hz : c.Z.Contains z) (hw : c.Z.Contains w)
    (lo : 237/1000 ≤ z) (h : z < w) (hi : w ≤ 119/500) :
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
  obtain ⟨hz',hr⟩ := selected_args lo (h.le.trans hi)
  obtain ⟨hw',hr'⟩ := selected_args (lo.trans h.le) hi
  have hez : system z ![selected z 0,selected z 1,selected z 2] = 0 := by
    simpa [system] using hx'
  have hew : system w ![selected w 0,selected w 1,selected w 2] = 0 := by
    simpa [system] using hy'
  unfold speedCheck at had
  cases hj : Comparison.speed c adjusted with
  | none => simp [hj] at had
  | some j =>
    have hj₀ : j.rational.hi ≤ (1241/1000:ℚ) := by simpa [speedCheck,hj] using had
    have hj' : (j.hi:ℝ)/(GridInterval.scale:ℝ) ≤ 1241/1000 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hj₀
      push_cast at h'
      simpa [GridInterval.rational] using h'
    have hu := speed_sound h (Atlas.selected_mem hc hz).1 (Atlas.selected_mem hc hw).1
      h₀ h₁ h₂ hj
    rw [adjusted_root hw' hr' hew, adjusted_root hz' hr hez] at hu
    have hu' : Comparison.corrected w (selected w 0) (selected w 1) (selected w 2) -
        Comparison.corrected z (selected z 0) (selected z 1) (selected z 2) ≤
        (1241/1000:ℝ)*(w-z) :=
      (div_le_iff₀ hp).mp ((GridInterval.contains_iff.mp hu).2.trans hj')
    have ez := selected_window lo (h.le.trans hi)
    have ew := selected_window (lo.trans h.le) hi
    have ha := weighted_angle_error lo h.le hi
      (s := Gap.s z) (t := Gap.s w)
      ⟨ez.1,ez.2.1.le⟩ ⟨ew.1,ew.2.1.le⟩ (by rw [abs_sub_comm]; exact hd)
    have hL : S28.radius w * mass w (Gap.P w) (Gap.r w) (Gap.s w) -
        S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) ≤
          (1261/1000:ℝ)*(w-z) := by
      change Comparison.corrected w _ _ _ - Comparison.corrected z _ _ _ ≤ _ at hu'
      unfold Comparison.corrected at hu'
      change (S28.radius w * _ + legB w * (Gap.s w-Real.sin (Gap.s w))) -
        (S28.radius z * _ + legB z * (Gap.s z-Real.sin (Gap.s z))) ≤ _ at hu'
      change S28.radius w * mass w (Gap.P w) (Gap.r w) (Gap.s w) + _ -
        (S28.radius z * mass z (Gap.P z) (Gap.r z) (Gap.s z) + _) ≤ _ at hu'
      linarith only [hu',(abs_le.mp ha).1]
    have hm := mass_low hc hl hz lo (h.le.trans hi)
    have hR := radius_secant lo h.le hi
    obtain ⟨hp',hp'',_⟩ := radius_bounds (lo.trans h.le) hi
    have hh := mul_le_mul_of_nonneg_right hR (show 0 ≤ mass z (Gap.P z) (Gap.r z) (Gap.s z) by linarith)
    have hh' := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (61/100:ℝ)*(w-z) by positivity)
    have hh'' := mul_le_mul_of_nonneg_right hp'' (show 0 ≤ (1/100:ℝ)*(w-z) by positivity)
    by_contra hn
    have hn' := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp'
    nlinarith only [hL,hh,hh',hh'',hn',hp]

end MassSlope

namespace Atlas
open MassSlope

private theorem glue_mono {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (L : MonotoneOn f (Icc a b)) (R : MonotoneOn f (Icc b d)) :
    MonotoneOn f (Icc a d) := by
  intro x hx y hy h
  rcases le_total y b with h₁|h₁
  · exact L ⟨hx.1,h.trans h₁⟩ ⟨hy.1,h₁⟩ h
  rcases le_total x b with h₂|h₂
  · exact (L ⟨hx.1,h₂⟩ ⟨hab,le_rfl⟩ h₂).trans (R ⟨le_rfl,hbd⟩ ⟨h₁,hy.2⟩ h₁)
  · exact R ⟨h₂,hx.2⟩ ⟨h₁,hy.2⟩ h

private theorem band_mass {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ cells) (hQ : RootSlope.slopeCheck c Q = some true)
    (hs : Comparison.speedCheck c = some true) (had : MassSlope.speedCheck c = some true)
    (hl : lowerCheck c = true)
    {a b : ℝ} (ha : 237/1000 ≤ a) (hb : b ≤ 119/500)
    (hsub : ∀ z ∈ Icc a b, c.Z.Contains z) :
    MonotoneOn (fun z => -(mass z (Gap.P z) (Gap.r z) (Gap.s z)) - z/100) (Icc a b) := by
  intro z hz w hw h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have he := cell_secant hc hQ hs had hl (hsub z hz) (hsub w hw) (ha.trans hz.1) h (hw.2.trans hb)
  dsimp
  linarith only [he]

/-- A uniform upper secant bound for the normalized arc mass. -/
theorem mass_upper_secant {z w : ℝ} (lo : 237/1000 ≤ z) (h : z ≤ w)
    (hi : w ≤ 119/500) :
    mass w (Gap.P w) (Gap.r w) (Gap.s w) - mass z (Gap.P z) (Gap.r z) (Gap.s z) ≤
      -(1/100:ℝ)*(w-z) := by
  have hm : MonotoneOn (fun t => -(mass t (Gap.P t) (Gap.r t) (Gap.s t)) - t/100)
      (Icc (237/1000:ℝ) (119/500)) := by
    apply glue_mono (b := 9481/40000) (by norm_num) (by norm_num)
    · apply band_mass (by simp [cells] : cell138 ∈ cells) slope138 Comparison.speed138
        MassSlope.speed138 lower138 le_rfl (by norm_num)
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell138,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
    apply glue_mono (b := 9501/40000) (by norm_num) (by norm_num)
    · apply band_mass (by simp [cells] : cell139 ∈ cells) slope139 Comparison.speed139
        MassSlope.speed139 lower139 (by norm_num) (by norm_num)
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell139,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
    · apply band_mass (by simp [cells] : cell140 ∈ cells) slope140 Comparison.speed140
        MassSlope.speed140 lower140 (by norm_num) le_rfl
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell140,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
  have he := hm (show z ∈ Icc (237/1000:ℝ) (119/500) from ⟨lo,h.trans hi⟩)
    (show w ∈ Icc (237/1000:ℝ) (119/500) from ⟨lo.trans h,hi⟩) h
  dsimp at he
  linarith only [he]

theorem mass_strictAntiOn :
    StrictAntiOn (fun z => mass z (Gap.P z) (Gap.r z) (Gap.s z))
      (Icc (237/1000:ℝ) (119/500)) := by
  intro z hz w hw h
  have he := mass_upper_secant hz.1 h.le hw.2
  linarith only [he,h]

end Atlas
end
end Bellman.RightPilot.Arc25
