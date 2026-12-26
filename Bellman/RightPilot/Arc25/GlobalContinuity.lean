import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Arc25.Continuity
import Bellman.RightPilot.Arc25.Checked

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas

private theorem cell_closed (c : Cell) : IsClosed {z : ℝ | c.Z.Contains z} := by
  have he : {z : ℝ | c.Z.Contains z} =
      Icc ((c.Z.lo : ℝ)/GridInterval.scale) ((c.Z.hi : ℝ)/GridInterval.scale) := by
    ext z
    exact GridInterval.contains_iff
  rw [he]
  exact isClosed_Icc

private theorem list_closed (l : List Cell) :
    IsClosed {z : ℝ | ∃ c ∈ l, c.Z.Contains z} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : {z : ℝ | ∃ c ∈ a :: l, c.Z.Contains z} =
        {z | a.Z.Contains z} ∪ {z | ∃ c ∈ l, c.Z.Contains z} := by ext z; simp
    rw [he]
    exact (cell_closed a).union ih

private theorem list_continuous (l : List Cell) (f : ℝ → Vec)
    (h : ∀ c ∈ l, ContinuousOn f {z | c.Z.Contains z}) :
    ContinuousOn f {z | ∃ c ∈ l, c.Z.Contains z} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : {z | ∃ c ∈ a :: l, c.Z.Contains z} =
        {z | a.Z.Contains z} ∪ {z | ∃ c ∈ l, c.Z.Contains z} := by
      ext z
      simp
    rw [he]
    exact (h a (by simp)).union_isClosed (cell_closed a)
      (list_closed l) (ih (fun c hc => h c (by simp [hc])))

theorem selected_continuous :
    ContinuousOn selected (Icc (1709/10000 : ℝ) (119/500)) := by
  have hl : ∀ c ∈ cells, ContinuousOn selected {z | c.Z.Contains z} := by
    intro c hc
    obtain ⟨ha,T,ht⟩ := checked_runs c hc
    exact Cell.continuous_branch_of_runXYZ ha (unique_in_cell c hc) ht selected
      (fun z hz => selected_mem hc hz)
  apply (list_continuous cells selected hl).mono
  intro z hz
  obtain ⟨c,hc,hz'⟩ := covers hz.1 hz.2
  exact ⟨c,hc,hz'⟩

private theorem pneg_checked : cells.all (fun c => decide (c.P.hi < 0)) = true := by
  decide +kernel

private theorem selected_pneg {z : ℝ} (hz : z ∈ Icc (1709/10000 : ℝ) (119/500)) :
    selected z 0 < 0 := by
  obtain ⟨c,hc,hz'⟩ := covers hz.1 hz.2
  have hp := (selected_mem hc hz').1.2.1
  have hn : c.P.hi < 0 := of_decide_eq_true (List.all_eq_true.mp pneg_checked c hc)
  have hn' : (c.P.hi : ℝ)/GridInterval.scale < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hn) GridInterval.grid_positive
  exact (GridInterval.contains_iff.mp hp).2.trans_lt hn'

private theorem total_expanded {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    total z p q r = S28.radius z *
      (cosEnd z r + (legB z / legA z)*(-Real.sin r + sinEnd z r) -
        p / Real.sqrt (p*p+q*q) +
        (1-legA z)*(-(q / Real.sqrt (p*p+q*q)) / legB z) +
        (1 / legA z)*(r-endAngle z r)) := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  simp only [total, mass, weight, kappa, eta, nu, direction, pointP,
    Complex.smul_re, Complex.smul_im, Complex.norm_def, Complex.normSq_apply,
    smul_eq_mul, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, hc, hs]
  ring

private theorem total_continuousOn {S : Set ℝ} {p q r : ℝ → ℝ}
    (hp : ContinuousOn p S) (hq : ContinuousOn q S) (hr : ContinuousOn r S)
    (hz : ∀ z ∈ S, z ∈ Ioo (0:ℝ) (1/2)) (hr' : ∀ z ∈ S, r z ∈ Icc (0:ℝ) 1)
    (hp' : ∀ z ∈ S, p z < 0) : ContinuousOn (fun z => total z (p z) (q z) (r z)) S := by
  intro z hzs
  have hz' := hz z hzs
  have hr'' := hr' z hzs
  have ha := legA_pos (show z < 1 by linarith [hz'.2])
  have hb := legB_pos hz'.1
  have hH : 0 < height z (r z) := by
    unfold height
    apply Real.sqrt_pos.2
    nlinarith [Real.cos_sq_le_one (r z), mul_nonneg hz'.1.le
      (show 0 ≤ 1-(Real.cos (r z))^2 by linarith [Real.cos_sq_le_one (r z)]), hz'.2]
  have hC : 0 < cosEnd z (r z) := by
    unfold cosEnd
    apply add_pos_of_pos_of_nonneg (mul_pos ha hH)
    apply mul_nonneg hz'.1.le
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hr''.1, Real.pi_pos], by linarith [hr''.2, Real.pi_gt_three]⟩
  have hN : Real.sqrt (p z*p z+q z*q z) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (q z), hp' z hzs]
  have he : (fun z => total z (p z) (q z) (r z)) =ᶠ[nhdsWithin z S]
      (fun z => S28.radius z *
      (cosEnd z (r z) + (legB z / legA z)*(-Real.sin (r z) + sinEnd z (r z)) -
        p z / Real.sqrt (p z*p z+q z*q z) +
        (1-legA z)*(-(q z / Real.sqrt (p z*p z+q z*q z)) / legB z) +
        (1 / legA z)*(r z-endAngle z (r z)))) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact total_expanded (hz w hw) (hr' w hw)
  have hpz := hp z hzs
  have hqz := hq z hzs
  have hrz := hr z hzs
  have hid : ContinuousWithinAt (fun x : ℝ => x) S z := continuousWithinAt_id
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hC' := hC.ne'
  have hN' := hN
  have hcont : ContinuousWithinAt (fun z => S28.radius z *
      (cosEnd z (r z) + (legB z / legA z)*(-Real.sin (r z) + sinEnd z (r z)) -
        p z / Real.sqrt (p z*p z+q z*q z) +
        (1-legA z)*(-(q z / Real.sqrt (p z*p z+q z*q z)) / legB z) +
        (1 / legA z)*(r z-endAngle z (r z)))) S z := by
    have hA : ContinuousWithinAt legA S z := by
      unfold legA
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.sub continuousWithinAt_id)
    have hB : ContinuousWithinAt legB S z := by
      unfold legB
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt continuousWithinAt_id
    have hco := Real.continuous_cos.continuousAt.comp_continuousWithinAt hrz
    have hsi := Real.continuous_sin.continuousAt.comp_continuousWithinAt hrz
    have hHt : ContinuousWithinAt (fun x => height x (r x)) S z := by
      unfold height
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.sub (continuousWithinAt_id.mul (hco.pow 2)))
    have hCe : ContinuousWithinAt (fun x => cosEnd x (r x)) S z := by
      unfold cosEnd
      exact (hA.mul hHt).add (continuousWithinAt_id.mul hco)
    have hSe : ContinuousWithinAt (fun x => sinEnd x (r x)) S z := by
      unfold sinEnd
      exact (hB.mul hHt).sub ((hA.mul hB).mul hco)
    have hEnd : ContinuousWithinAt (fun x => endAngle x (r x)) S z := by
      unfold endAngle
      exact Real.continuous_arctan.continuousAt.comp_continuousWithinAt (hSe.div hCe hC')
    unfold S28.radius
    have hNcont : ContinuousWithinAt (fun x => Real.sqrt (p x*p x+q x*q x)) S z :=
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        ((hpz.mul hpz).add (hqz.mul hqz))
    exact (hA.mul hB).mul
      ((((hCe.add ((hB.div hA ha').mul (hsi.neg.add hSe))).sub
        (hpz.div hNcont hN')).add
        ((continuousWithinAt_const.sub hA).mul
          ((hqz.div hNcont hN').neg.div hB hb'))).add
        ((continuousWithinAt_const.div hA ha').mul (hrz.sub hEnd)))
  exact hcont.congr_of_eventuallyEq he (total_expanded hz' hr'')

theorem arcLength_continuous :
    ContinuousOn arcLength (Icc (1709/10000 : ℝ) (119/500)) := by
  let S := Icc (1709/10000 : ℝ) (119/500)
  have hs (i : Fin 3) : ContinuousOn (fun z => selected z i) S :=
    (continuous_apply i).comp_continuousOn selected_continuous
  apply total_continuousOn (hs 0) (hs 1) (hs 2)
  · intro z hz
    constructor <;> dsimp [S] at hz <;> linarith [hz.1,hz.2]
  · intro z hz
    have hb := selected_spec hz.1 hz.2
    obtain ⟨⟨c,hc,hh⟩,_⟩ := hb
    have ha := (checked_runs c hc).1
    exact (ha.range hh.1 ((Cell.domain_coords hh.1).mpr hh)).2
  · exact fun z hz => selected_pneg hz

end Bellman.RightPilot.Arc25.Atlas
