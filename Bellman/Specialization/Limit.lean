import Bellman.Specialization.Thin
open Bellman.General Bellman.SO2 Bellman.Analysis Set Filter Topology
noncomputable section
namespace Bellman.Specialization

def value (z : ℝ) := if h : 0 < z ∧ z ≤ 1/2 then (triangle z h.1 h.2).E else 0

theorem formula {z : ℝ} (h : 0 < z) (u : z ≤ 1/2) :
    value z = legA z * legB z / (triangle z h u).D := by
  have eq := (normals (legA_pos (by linarith : z < 1)) (legB_pos h)).2.2.2
  rw [value,dif_pos ⟨h,u⟩,(triangle z h u).existence.2.1]
  exact congrArg (fun x => x / (triangle z h u).D) eq

theorem near_zero : ∀ᶠ z : ℝ in 𝓝[>] 0,
    0 < z ∧ z ≤ 1/2 ∧ 2*legB z ≤ D₀/2 := by
  have h : Tendsto (fun z : ℝ => 2*legB z) (𝓝[>] 0) (𝓝 0) := by
    have t : Continuous (fun z : ℝ => 2*legB z) := by unfold legB; fun_prop
    simpa [legB] using t.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),h.eventually
    (gt_mem_nhds (half_pos D₀_pos))] with z hz hu hb
  exact ⟨hz,le_of_lt hu,le_of_lt hb⟩

theorem estimate {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2) (hb : 2*legB z ≤ D₀/2) :
    |value z / Real.sqrt (z*(1-z)) - ζ| ≤ 4/(D₀^2)*legB z ∧
    |value z - ζ * Real.sqrt z| ≤ ((D₀+2)*2/(D₀^2))*z := by
  let d := (triangle z hz hu).D
  let a := legA z
  let b := legB z
  have ha : 0 < a := legA_pos (by linarith)
  have hp : 0 < b := legB_pos hz
  have sq : a^2+b^2=1 := legs_sq hz.le (by linarith)
  have h₀ := D₀_pos
  have h : |d-D₀| ≤ 2*b := thin_D ha hp sq
  have hd : 0 < d := (triangle z hz hu).existence.1
  have lo : D₀/2 ≤ d := by change 2*b ≤ D₀/2 at hb; linarith [abs_le.mp h]
  have den : D₀^2/2 ≤ d*D₀ := by nlinarith
  have id : Real.sqrt (z*(1-z)) = a*b := by
    rw [Real.sqrt_mul hz.le,mul_comm]; rfl
  rw [formula hz hu,id,strip.1]
  change |a*b/d/(a*b)-1/D₀| ≤ 4/D₀^2*b ∧ |a*b/d-1/D₀*b| ≤ _
  constructor
  · rw [show a*b/d/(a*b)-1/D₀ = (D₀-d)/(d*D₀) by field_simp; ring,
      abs_div,abs_of_pos (mul_pos hd h₀),abs_sub_comm,div_le_iff₀ (mul_pos hd h₀)]
    apply h.trans
    calc
      _ = 4/D₀^2*b*(D₀^2/2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left den (by positivity)
  · have ah : |a-1| ≤ b := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos ha hp]
    have numer : |a*D₀-d| ≤ (D₀+2)*b := by
      rw [show a*D₀-d = (a-1)*D₀ + (D₀-d) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos h₀,abs_sub_comm D₀ d]
      linarith [mul_le_mul_of_nonneg_right ah h₀.le]
    rw [show a*b/d-1/D₀*b = (a*D₀-d)*b/(d*D₀) by field_simp; ring,
      abs_div,abs_of_pos (mul_pos hd h₀),abs_mul,abs_of_pos hp,div_le_iff₀ (mul_pos hd h₀)]
    have bsq : b^2=z := legB_sq hz.le
    calc
      _ ≤ (D₀+2)*b*b := mul_le_mul_of_nonneg_right numer hp.le
      _ = (D₀+2)*2/D₀^2*z*(D₀^2/2) := by rw [← bsq]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left den (by positivity)

theorem limit : Tendsto (fun z => value z / Real.sqrt (z*(1-z))) (𝓝[>] 0) (𝓝 ζ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t : Continuous (fun z => 4/D₀^2*legB z) := by unfold legB; fun_prop
  have e : Tendsto (fun z => 4/D₀^2*legB z) (𝓝[>] 0) (𝓝 0) := by
    simpa [legB] using t.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ e
  filter_upwards [near_zero] with z hz
  rw [Real.dist_eq]
  exact (estimate hz.1 hz.2.1 hz.2.2).1

theorem asymptotic : (fun z => value z - ζ * Real.sqrt z) =O[𝓝[>] 0] (fun z => z) := by
  apply Asymptotics.IsBigO.of_bound ((D₀+2)*2/(D₀^2))
  filter_upwards [near_zero] with z hz
  simp only [Real.norm_eq_abs,abs_of_pos hz.1]
  exact (estimate hz.1 hz.2.1 hz.2.2).2

theorem strip_limit {γ : ℕ → Curve} {η : Curve} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hs : ∀ n, a n ^ 2 + b n ^ 2 = 1)
    (h : Tendsto b atTop (𝓝 0)) (hn : ∀ n, γ n ∈ normalized)
    (hm : ∀ n, (right (ha n) (hb n)).m (range (γ n)) = (right (ha n) (hb n)).D)
    (lim : Tendsto γ atTop (𝓝 η)) : η ∈ normalized ∧ width (range η) = D₀ ∧
      (length η).toReal = 1 := by
  have e := compact_normalized.isClosed.mem_of_tendsto lim (Eventually.of_forall hn)
  have w : width (range η) = D₀ := by
    apply tendsto_nhds_unique (width_continuous.continuousAt.tendsto.comp lim)
    rw [tendsto_iff_dist_tendsto_zero]
    have t : Tendsto (fun n => 4*b n) atTop (𝓝 0) := by
      simpa using h.const_mul (4 : ℝ)
    apply squeeze_zero (fun _ => dist_nonneg) _ t
    intro n
    have x := thin_score (ha n) (hb n) (hs n) (hn n)
    have y := thin_D (ha n) (hb n) (hs n)
    simp only [Function.comp_apply,Real.dist_eq,abs_le]
    constructor <;> linarith [abs_le.mp x,abs_le.mp y,hm n]
  have d := width_ratio η (normalized_rect e)
  rw [w] at d
  exact ⟨e,w,le_antisymm (normalized_real e)
    ((mul_le_mul_right D₀_pos).mp (by simpa using d))⟩

end Bellman.Specialization
