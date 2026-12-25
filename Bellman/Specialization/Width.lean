import Bellman.Analysis.Reparam
import Bellman.Triangle.Optimization
import Bellman.Specialization.RightTriangle

open Bellman.SO2 Bellman.General Bellman.Analysis Set
open scoped ENNReal
noncomputable section
namespace Bellman.Specialization

def breadth (S : Set ℂ) (q : ℂ) := support S q + support S (-q)
def width (S : Set ℂ) := sInf (breadth S '' Metric.sphere 0 1)

theorem width_min {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ breadth S q = width S ∧
      ∀ r : ℂ, ‖r‖ = 1 → width S ≤ breadth S r := by
  have c := support_cont h e
  have cont : Continuous (breadth S) := c.add (c.comp continuous_neg)
  have ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨_,hg⟩ := ((isCompact_sphere (0 : ℂ) 1).image cont).exists_isLeast (ne.image _)
  obtain ⟨q,hq,rfl⟩ := hg.1
  exact ⟨q,by simpa using hq,hg.csInf_eq.symm,fun r hr => by
    unfold width; rw [hg.csInf_eq]; exact hg.2 (mem_image_of_mem _ (by simpa using hr))⟩

theorem width_transform {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (t : ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    width ((fun p => c • p+t) '' S) = c*width S := by
  let f := fun p : ℂ => c • p + t
  have eq (q : ℂ) : breadth (f '' S) q = c*breadth S q := by
    have d (n : ℂ) := transform h e n 1 t hc
    simp only [one_mul,map_one] at d
    unfold breadth f
    rw [d,d,neg_dot]; ring
  obtain ⟨q,hq,er,br⟩ := width_min h e
  obtain ⟨s,hs,es,bs⟩ := width_min (h.image (show Continuous f by unfold f; fun_prop)) (e.image f)
  apply le_antisymm
  · have a := bs q hq
    rw [eq,er] at a
    exact a
  · rw [eq] at es
    exact (mul_le_mul_of_nonneg_left (br s hs) hc).trans_eq es

theorem scale_width (γ : Curve) (c : ℝ) (hc : 0 < c) :
    width (range (scale c γ)) = c*width (range γ) := by
  simpa only [add_zero,← range_comp,Function.comp_def] using
    width_transform (isCompact_range γ.continuous) (range_nonempty _) 0 hc.le

theorem width_continuous : Continuous (fun γ : Curve => width (range γ)) := by
  have b (γ η : Curve) : width (range γ) ≤ width (range η) + 2*dist γ η := by
    have h := isCompact_range η.continuous
    have e : (range γ).Nonempty := range_nonempty _
    obtain ⟨q,hq,eq,_⟩ := width_min h (range_nonempty _)
    obtain ⟨_,_,_,b⟩ := width_min (isCompact_range γ.continuous) e
    have a : ∀ p ∈ range γ, ∃ r ∈ range η, dist p r ≤ dist γ η := by
      rintro _ ⟨t,rfl⟩
      exact ⟨η t,mem_range_self _,ContinuousMap.dist_apply_le_dist t⟩
    have u := support_le_of_near e h a q
    have v := support_le_of_near e h a (-q)
    rw [norm_neg,hq] at v
    rw [hq] at u
    have d := b q hq
    unfold breadth at d eq
    linarith
  suffices LipschitzWith 2 (fun γ : Curve => width (range γ)) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro γ η
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  have d := b η γ
  rw [dist_comm] at d
  exact abs_sub_le_iff.mpr ⟨by linarith [b γ η],by linarith⟩

def D₀ := sSup ((fun γ : Curve => width (range γ)) '' normalized)
def ζ := sInf {l : ℝ | ∃ γ : Curve, Rectifiable γ ∧ 1 ≤ width (range γ) ∧
   (length γ).toReal = l}

theorem maximum_width : ∃ γ ∈ normalized, width (range γ) = D₀ ∧
    ∀ η ∈ normalized, width (range η) ≤ D₀ := by
  have e : normalized.Nonempty := ⟨_,normalized_zero⟩
  obtain ⟨_,hg⟩ := (compact_normalized.image width_continuous).exists_isGreatest (e.image _)
  obtain ⟨γ,hγ,rfl⟩ := hg.1
  exact ⟨γ,hγ,hg.csSup_eq.symm,fun η hη => by
    unfold D₀; rw [hg.csSup_eq]; exact hg.2 (mem_image_of_mem _ hη)⟩

def elbow : Curve := ⟨fun t => (((t : ℝ)-1/2)/2 : ℝ) + (|((t : ℝ)-1/2)|/2 : ℝ) * Complex.I,
  by fun_prop⟩

theorem elbow_norm : elbow ∈ normalized := by
  constructor
  · simp [elbow]
  apply LipschitzWith.of_dist_le_mul
  intro s t
  let x : ℝ := (s : ℝ)-1/2
  let y : ℝ := (t : ℝ)-1/2
  have eq : elbow s - elbow t = (((x-y)/2 : ℝ) : ℂ) +
      (((|x|-|y|)/2 : ℝ) : ℂ) * Complex.I := by
    simp only [elbow,ContinuousMap.coe_mk,x,y]
    push_cast
    ring
  rw [dist_eq_norm,eq,NNReal.coe_one,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change _ ≤ |(s : ℝ)-(t : ℝ)|
  rw [show (s : ℝ)-(t : ℝ) = x-y by unfold x y; ring]
  linarith [abs_abs_sub_abs_le_abs_sub x y]

theorem D₀_pos : 0 < D₀ := by
  obtain ⟨_,_,_,b⟩ := maximum_width
  refine lt_of_lt_of_le ?_ (b elbow elbow_norm)
  have h := isCompact_range elbow.continuous
  obtain ⟨q,hq,eq,_⟩ := width_min h (range_nonempty _)
  by_contra! bad
  have a (t : unitInterval) := dot_le_support h (mem_range_self (f := elbow) t) q
  have d (t : unitInterval) := dot_le_support h (mem_range_self (f := elbow) t) (-q)
  have zero (t : unitInterval) : dot q (elbow t) = 0 := by
    let m : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    have em : elbow m = 0 := elbow_norm.1
    have i := a m
    have j := d m
    rw [em,dot_zero] at i j
    unfold breadth at eq
    have k := d t
    rw [neg_dot] at k
    linarith [a t]
  have u := zero 0
  have v := zero 1
  norm_num [elbow,dot,Complex.mul_re,Complex.mul_im,abs_of_neg] at u v
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at v
  have z : q = 0 := Complex.ext (by change q.re = 0; linarith) (by change q.im = 0; linarith)
  simp [z] at hq

theorem width_ratio (γ : Curve) (hg : Rectifiable γ) :
    width (range γ) ≤ (length γ).toReal*D₀ := by
  apply homogeneous_bound width D₀ scale_width _ γ hg
  intro ξ hx
  obtain ⟨η,hη,t,eq⟩ := represent ξ hx
  obtain ⟨_,_,_,b⟩ := maximum_width
  have a := b η hη
  have r := width_transform (isCompact_range ξ.continuous) (range_nonempty _) t
    (c := 1) zero_le_one
  simp only [one_smul,one_mul] at r
  rwa [eq,r] at a

theorem strip : ζ = 1/D₀ ∧
    ∃ γ : Curve, Rectifiable γ ∧ 1 ≤ width (range γ) ∧ (length γ).toReal = ζ := by
  obtain ⟨η,hη,eq,_⟩ := maximum_width
  have p := D₀_pos
  have c := div_pos one_pos p
  let γ := scale (1/D₀) η
  have hr : Rectifiable γ := scale_rect (normalized_rect hη) c
  have he : 1 ≤ width (range γ) := by
    unfold γ
    rw [scale_width _ _ c,eq,div_mul_cancel₀ _ p.ne']
  have hu : (length γ).toReal ≤ 1/D₀ := by
    unfold γ
    rw [scale_real _ c]
    simpa using mul_le_mul_of_nonneg_left (normalized_real hη) c.le
  let L := {l : ℝ | ∃ γ : Curve, Rectifiable γ ∧ 1 ≤ width (range γ) ∧ (length γ).toReal = l}
  have mem : (length γ).toReal ∈ L := ⟨γ,hr,he,rfl⟩
  have low : 1/D₀ ∈ lowerBounds L := by
    rintro _ ⟨ξ,hx,h,rfl⟩
    exact (div_le_iff₀ p).mpr (h.trans (width_ratio ξ hx))
  have b : ζ ≤ (length γ).toReal := csInf_le ⟨_,low⟩ mem
  have a : 1/D₀ ≤ ζ := le_csInf ⟨_,mem⟩ low
  exact ⟨le_antisymm (b.trans hu) a,γ,hr,he,le_antisymm (hu.trans a) b⟩
end Bellman.Specialization
