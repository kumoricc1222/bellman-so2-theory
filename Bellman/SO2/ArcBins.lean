import Bellman.SO2.ArcMeshError

/-! Bin masses for a regularly spaced angular mesh. The estimates depend on
the bin width and mesh size, so the mesh need not align with the bin edges. -/

namespace Bellman.SO2

open Set

theorem sum_bin_le_width_add_step {h w left right a : ℝ} {s : Finset ℕ}
    (hh : 0 ≤ h) (hw : w ≤ h) (hwidth : left ≤ right)
    (hmem : ∀ i ∈ s, a+(i : ℝ)*h ∈ Icc left right) :
    ∑ _ ∈ s, w ≤ right-left+h := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp; linarith only [hh,hwidth]
  · let lo := s.min' hn
    let hi := s.max' hn
    have hsub : s ⊆ Finset.Icc lo hi := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
    have hcard := Finset.card_le_card hsub
    have hlh : lo ≤ hi := (Finset.mem_Icc.mp (hsub (Finset.min'_mem s hn))).2
    have hsize : (s.card : ℝ) ≤ (hi : ℝ)-(lo : ℝ)+1 := by
      rw [Nat.card_Icc] at hcard
      have hc : s.card+lo ≤ hi+1 := by omega
      have hc' : ((s.card+lo : ℕ) : ℝ) ≤ (hi+1 : ℕ) := by exact_mod_cast hc
      push_cast at hc'
      linarith only [hc']
    have hlo := (hmem lo (Finset.min'_mem s hn)).1
    have hhi := (hmem hi (Finset.max'_mem s hn)).2
    calc
      _ ≤ ∑ _ ∈ s, h := Finset.sum_le_sum fun _ _ => hw
      _ = (s.card : ℝ)*h := by simp
      _ ≤ ((hi : ℝ)-(lo : ℝ)+1)*h := mul_le_mul_of_nonneg_right hsize hh
      _ ≤ _ := by nlinarith only [hlo,hhi]

theorem selected_bin_mass {p q left right : ℝ} {k : ℕ}
    (hpq : p ≤ q) (hlr : left ≤ right) (s : Finset (Fin (k+1)))
    (hmem : ∀ i ∈ s, meshMidpoint p q k i.val ∈ Icc left right) :
    ∑ _ ∈ s, meshWeight p q k ≤ right-left+(q-p)/(k+1) := by
  let h := (q-p)/((k:ℝ)+1)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hpq) (by positivity)
  have hw : meshWeight p q k ≤ h := by
    have hsum := meshWeight_total_le hpq k
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1)).mpr
    linarith only [hsum, mul_comm ((k:ℝ)+1) (meshWeight p q k)]
  let emb : Fin (k+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hbin : ∀ i ∈ s.map emb, p+h/2+(i:ℝ)*h ∈ Icc left right := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hmid : p+h/2+((emb j : ℕ):ℝ)*h = meshMidpoint p q k j.val := by
      change p+h/2+(j.val:ℝ)*h = _
      unfold h meshMidpoint meshAngle
      push_cast
      ring
    rw [hmid]
    exact hmem _ hj
  have h := sum_bin_le_width_add_step (s := s.map emb) hh hw hlr hbin
  simpa only [Finset.sum_map] using h

theorem cis_dist_le_angle_diff (u v : ℝ) : ‖cis u-cis v‖ ≤ |u-v| := by
  have hzero (x : ℝ) : ‖cis x-1‖ = 2*|Real.sin (x/2)| := by
    have he : cis x-1 = cis (x/2)*(cis (x/2)-cis (-x/2)) := by
      rw [mul_sub,← cis_add,← cis_add,show x/2+x/2=x by ring,
        show x/2 + -x/2=0 by ring,cis_zero]
    rw [he,norm_mul,norm_cis,one_mul]
    have hd : cis (x/2)-cis (-x/2) = ((2*Real.sin (x/2) : ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;>
        simp only [Complex.sub_re,Complex.sub_im,cis_re,cis_im,neg_div,Real.cos_neg,Real.sin_neg,
          Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
    rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Complex.norm_I,mul_one]
  have he : cis u-cis v = cis v*(cis (u-v)-1) := by
    rw [mul_sub,mul_one,← cis_add,show v+(u-v)=u by ring]
  rw [he,norm_mul,norm_cis,one_mul,hzero]
  have h := Real.abs_sin_le_abs (x := (u-v)/2)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith only [h]

/-- To bound an affine segment of forces it suffices to bound its endpoints. -/
theorem norm_affine_le {b d : ℂ} {t M R : ℝ} (ht : 0 ≤ t) (hM : t ≤ M)
    (h₀ : ‖b‖ ≤ R) (h₁ : ‖b+M • d‖ ≤ R) :
    ‖b+t • d‖ ≤ R := by
  rcases (ht.trans hM).eq_or_lt with hzero | hp
  · have ht0 : t = 0 := by linarith only [ht,hM,hzero]
    simpa [ht0] using h₀
  let a := t/M
  have ha : 0 ≤ a := div_nonneg ht hp.le
  have hA : a ≤ 1 := (div_le_one hp).2 hM
  have he : b+t • d = (1-a) • b + a • (b+M • d) := by
    rw [sub_smul,one_smul,smul_add,smul_smul,show a*M=t from div_mul_cancel₀ _ hp.ne']
    abel
  rw [he]
  calc
    _ ≤ ‖(1-a) • b‖ + ‖a • (b+M • d)‖ := norm_add_le _ _
    _ ≤ (1-a)*R+a*R := by
      simp only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg (sub_nonneg.mpr hA)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hA)) (mul_le_mul_of_nonneg_left h₁ ha)
    _ = _ := by ring

end Bellman.SO2
