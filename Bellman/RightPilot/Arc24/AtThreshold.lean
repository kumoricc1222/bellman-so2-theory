import Bellman.RightPilot.Arc24.Candidate

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Joined
open Arc25 Frame Continue25.Contact
noncomputable section

open private reduce_collapsed from Bellman.RightPilot.Arc24.Configuration in
private theorem threshold_data :
    let z := threshold
    let p := Atlas.selected z 0
    let q := Atlas.selected z 1
    let r := Atlas.selected z 2
    χ z = incomingAngle p q ∧ Joined.r z = r ∧ h z = 0 ∧
      P z = pointP p q ∧ Q z = pointP p q ∧ B z = pointB z p q ∧
      C z = pointC z p q r ∧ D z = pointD z p q r := by
  let z := threshold
  let p := Atlas.selected z 0
  let q := Atlas.selected z 1
  let r₀ := Atlas.selected z 2
  obtain ⟨hz,hr,hroot,hp,hq,hB⟩ := at_contact
  have hχ : χ z = incomingAngle p q := by
    change selected threshold 0 = _
    rw [at_threshold]
    rfl
  have hr₀ : r z = r₀ := by
    change selected threshold 1 = _
    rw [at_threshold]
    rfl
  have hL : 0 < Real.sqrt (p*p+q*q) :=
    distance_pos (Ioo_subset_Icc_self threshold_spec.1)
  have hu : U (χ z) = direction (pointP p q) := by
    rw [hχ]
    exact (angle_parameter p q hp.le hq.le hL).2
  have hv : V z (χ z) r₀ = direction (pointB z p q - pointP p q) := by
    unfold V
    rw [hu]
    have hj := (force_jumps hz hr hroot).2
    dsimp only [z,p,q,r₀] at *
    linear_combination -hj
  obtain ⟨_,_,_,hc,v₀,l₀,h₀,hv₀,hl₀,hh,hP,hBB⟩ := contact_root
  subst h₀
  rw [zero_smul,add_zero] at hBB
  have hP' : pointP p q = v₀ • U (χ z) := hu ▸ hP
  have hB' : pointB z p q = pointP p q + l₀ • V z (χ z) r₀ := by
    rw [hv]
    exact hBB
  have hfit : configuration z (χ z) (r z) (v₀,0,l₀) := by
    rw [hr₀]
    exact reduce_collapsed hz hr hc hP' hB'
  let d₀' := d₀ z (r z) + v₀*d₁ z (r z) (U (χ z))
  have hrz : r z ∈ Icc (0:ℝ) 1 := by rw [hr₀]; exact hr
  have horig : original z ((v₀,0,l₀),d₀') :=
    (contacts_iff hz hrz).mpr ⟨hfit,rfl⟩
  have he : lengths z = ((v₀,0,l₀),d₀') :=
    (original_unique (included (z := z) (by
      exact ⟨by linarith only [threshold_spec.1.1],le_rfl⟩))).unique
      (lengths_spec (included (z := z) (by
        exact ⟨by linarith only [threshold_spec.1.1],le_rfl⟩))) horig
  have hv' : v z = v₀ := congrArg (fun x : (ℝ × ℝ × ℝ) × ℝ => x.1.1) he
  have hh' : h z = 0 := congrArg (fun x : (ℝ × ℝ × ℝ) × ℝ => x.1.2.1) he
  have hl' : ell z = l₀ := congrArg (fun x : (ℝ × ℝ × ℝ) × ℝ => x.1.2.2) he
  have hd' : d z = d₀' := congrArg Prod.snd he
  have hp' : p = v₀*(U (χ z)).re := by
    simpa only [pointP,Complex.smul_re,smul_eq_mul] using congrArg Complex.re hP'
  have hq' : q = v₀*(U (χ z)).im := by
    simpa only [pointP,Complex.smul_im,smul_eq_mul] using congrArg Complex.im hP'
  have hD : pointD z p q r₀ = (⟨0,d₀'⟩ : ℂ) := by
    rw [hp',hq',pointD_eq hz hr]
    change (⟨0,d₀ z r₀ + v₀*d₁ z r₀ (U (χ z))⟩ : ℂ) = _
    rw [← hr₀]
  have hC : C₀ z (r z) + v₀ • C₁ z (r z) (U (χ z)) = pointC z p q r₀ := by
    rw [hr₀]
    rw [← center_eq hz hr]
    unfold pointC
    rw [hp',hq',pointD_eq hz hr]
  refine ⟨hχ,hr₀,hh',?_,?_,?_,?_,?_⟩
  · change P z = _
    exact (show P z = v₀ • U (χ z) by rw [P,hv']).trans hP'.symm
  · change Q z = _
    rw [Q,hh',zero_smul,add_zero]
    exact (show P z = v₀ • U (χ z) by rw [P,hv']).trans hP'.symm
  · change B z = _
    rw [B,Q,hh',zero_smul,add_zero,hl',hr₀]
    have hpz : P z = pointP p q := (show P z = v₀ • U (χ z) by rw [P,hv']).trans hP'.symm
    rw [hpz]
    exact hB'.symm
  · change C z = _
    rw [C,hv']
    exact hC
  · change D z = _
    rw [D,hd']
    exact hD.symm

/-- The inserted segment vanishes and the remaining vertices agree with S25. -/
theorem at_threshold_points :
    χ threshold = incomingAngle (Atlas.selected threshold 0) (Atlas.selected threshold 1) ∧
    r threshold = Atlas.selected threshold 2 ∧ h threshold = 0 ∧
    P threshold = pointP (Atlas.selected threshold 0) (Atlas.selected threshold 1) ∧
    Q threshold = pointP (Atlas.selected threshold 0) (Atlas.selected threshold 1) ∧
    B threshold = pointB threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1) ∧
    C threshold = pointC threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1)
      (Atlas.selected threshold 2) ∧
    D threshold = pointD threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1)
      (Atlas.selected threshold 2) := threshold_data

/-- The zero inserted segment contributes no length. The two path
parameterizations may differ. -/
theorem length_at_threshold :
    length (candidate threshold).toContinuousMap =
      length (Arc25.candidate threshold (Atlas.selected threshold 0)
        (Atlas.selected threshold 1) (Atlas.selected threshold 2)) := by
  obtain ⟨_,hr,_,hp,hq,hb,hc,hd⟩ := at_threshold_points
  have hi : threshold ∈ interval := included
    (show threshold ∈ geometric from
      ⟨by linarith only [threshold_spec.1.1],le_rfl⟩)
  obtain ⟨hz,hr'⟩ := ranges hi
  have hz' : threshold ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,by linarith only [hz.2]⟩
  have hρ : 0 ≤ rad25 threshold :=
    div_nonneg zero_le_one (legA_pos (by linarith only [hz.2] : threshold < 1)).le
  have hs : s threshold ≤ r threshold := (arc_order hi).2.le
  change length (Arc24.path threshold (P threshold) (Q threshold) (B threshold)
    (C threshold) (D threshold) (rad25 threshold) (r threshold) (s threshold)).toContinuousMap = _
  rw [Arc24.path_length hz' _ _ _ _ _ hρ hs]
  change _ = length (Arc25.path threshold
    (pointP (Atlas.selected threshold 0) (Atlas.selected threshold 1))
    (pointB threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1))
    (pointC threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1) (Atlas.selected threshold 2))
    (pointD threshold (Atlas.selected threshold 0) (Atlas.selected threshold 1) (Atlas.selected threshold 2))
    (rad25 threshold) (Atlas.selected threshold 2) (endAngle threshold (Atlas.selected threshold 2))).toContinuousMap
  have hs25 : endAngle threshold (Atlas.selected threshold 2) ≤ Atlas.selected threshold 2 :=
    (endAngle_spec hz at_contact.2.1).2.2.2
  rw [Arc25.path_length hz' _ _ _ _ hρ hs25]
  rw [hp,hq,hb,hc,hd,hr]
  simp only [s,hr,Arc24.len,Arc25.len,sub_self,norm_zero,add_zero]

end
end Bellman.RightPilot.Arc24.Joined
