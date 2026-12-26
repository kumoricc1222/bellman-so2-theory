import Bellman.RightPilot.Arc25.InitialRise
import Bellman.RightPilot.Arc25.InitialSlope
import Bellman.RightPilot.Arc25.Checked

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas
open RootSlope

noncomputable def leg3 (z : ℝ) := third z (selected z 0) (selected z 1) (selected z 2)

private theorem band_third {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ cells) (hQ : slopeCheck c Q = some true) (hs : rises c = true)
    {a b : ℝ} (hsub : ∀ z ∈ Icc a b, c.Z.Contains z) :
    MonotoneOn (fun z => leg3 z - z) (Icc a b) := by
  intro z hz w hw h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨hx,rx⟩ := selected_mem hc (hsub z hz)
  obtain ⟨hy,ry⟩ := selected_mem hc (hsub w hw)
  have hi := third_increase (x := selected z) (y := selected w)
    (checked_runs c hc).1 hQ hs h hx hy rx ry
  dsimp [leg3]
  linarith only [hi]

private theorem join_bands {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (L : MonotoneOn f (Icc a b)) (R : MonotoneOn f (Icc b d)) :
    MonotoneOn f (Icc a d) := by
  intro x hx y hy h
  rcases le_total y b with h₁|h₁
  · exact L ⟨hx.1,h.trans h₁⟩ ⟨hy.1,h₁⟩ h
  rcases le_total x b with h₂|h₂
  · exact (L ⟨hx.1,h₂⟩ ⟨hab,le_rfl⟩ h₂).trans (R ⟨le_rfl,hbd⟩ ⟨h₁,hy.2⟩ h₁)
  · exact R ⟨h₂,hx.2⟩ ⟨h₁,hy.2⟩ h

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem leg3_growth : MonotoneOn (fun z => leg3 z - z)
    (Icc (1709/10000 : ℝ) (174025/1000000)) := by
  apply join_bands (b := 171150/1000000) (by norm_num) (by norm_num)
  · have hm : cell0 ∈ cells := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩
    apply band_third hm slope0 rises0
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell0,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 171400/1000000) (by norm_num) (by norm_num)
  · have hm : cell1 ∈ cells := List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩
    apply band_third hm slope1 rises1
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell1,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 171650/1000000) (by norm_num) (by norm_num)
  · have hm : cell2 ∈ cells := List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩
    apply band_third hm slope2 rises2
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell2,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 171775/1000000) (by norm_num) (by norm_num)
  · have hm : cell3 ∈ cells := List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩
    apply band_third hm slope3 rises3
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell3,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 171900/1000000) (by norm_num) (by norm_num)
  · have hm : cell4 ∈ cells := List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩
    apply band_third hm slope4 rises4
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell4,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 172025/1000000) (by norm_num) (by norm_num)
  · have hm : cell5 ∈ cells := List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩
    apply band_third hm slope5 rises5
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell5,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 172150/1000000) (by norm_num) (by norm_num)
  · have hm : cell6 ∈ cells := List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩
    apply band_third hm slope6 rises6
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell6,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 172275/1000000) (by norm_num) (by norm_num)
  · have hm : cell7 ∈ cells := List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩
    apply band_third hm slope7 rises7
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell7,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 172400/1000000) (by norm_num) (by norm_num)
  · have hm : cell8 ∈ cells := List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩
    apply band_third hm slope8 rises8
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell8,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 172525/1000000) (by norm_num) (by norm_num)
  · have hm : cell9 ∈ cells := List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩
    apply band_third hm slope9 rises9
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell9,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 173025/1000000) (by norm_num) (by norm_num)
  · have hm : cell10 ∈ cells := List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩
    apply band_third hm slope10 rises10
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell10,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  apply join_bands (b := 173525/1000000) (by norm_num) (by norm_num)
  · have hm : cell11 ∈ cells := List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩
    apply band_third hm slope11 rises11
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell11,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]
  · have hm : cell12 ∈ cells := List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩
    apply band_third hm slope12 rises12
    intro t ht
    rw [GridInterval.contains_iff]
    norm_num [cell12,GridInterval.scale]
    constructor <;> linarith only [ht.1,ht.2]

theorem leg3_strict : StrictMonoOn leg3 (Icc (1709/10000 : ℝ) (174025/1000000)) := by
  intro x hx y hy h
  have e := leg3_growth hx hy h.le
  dsimp at e
  linarith only [e,h]

end Bellman.RightPilot.Arc25.Atlas
