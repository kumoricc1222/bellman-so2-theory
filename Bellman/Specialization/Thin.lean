import Bellman.Specialization.Width
import Bellman.Triangle.Existence
open Set Bellman.SO2 Bellman.General Bellman.Analysis Filter Topology
noncomputable section
namespace Bellman.Specialization

theorem direction_delta {γ : Curve} (hg : γ ∈ normalized) (x y q : ℂ) (hq : ‖q‖=1) :
    |support (range γ) (q*x) - support (range γ) (q*y)| ≤ ‖x-y‖/2 := by
  have b : ∀ p ∈ range γ, ‖p‖ ≤ 1/2 := by
    rintro _ ⟨t,rfl⟩; exact normalized_bounded hg t
  have a (x y : ℂ) := support_diff (isCompact_range γ.continuous)
    (range_nonempty _) b (q*x) (q*y)
  simp only [← mul_sub,norm_mul,hq,one_mul,mul_one_div] at a
  exact abs_sub_le_iff.mpr ⟨a x y,by rw [norm_sub_rev]; exact a y x⟩

variable {a b : ℝ}
theorem thin_window (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1)
    {γ : Curve} (hg : γ ∈ normalized) {q : ℂ} (hq : ‖q‖ = 1) :
    |(right ha hb).phi (range γ) q - breadth (range γ) (q*Complex.I)| ≤ 2*b := by
  obtain ⟨hu,hv,hw,_⟩ := normals ha hb
  have a1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ab : 1-a ≤ b := by nlinarith [mul_pos ha hb]
  have e₁ : ‖(right ha hb).u-0‖ = b := by
    rw [hu,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hb,norm_neg,norm_one,mul_one]
  have e₂ : ‖(right ha hb).v-(-Complex.I)‖ = 1-a := by
    rw [hv,show a • (-Complex.I) - (-Complex.I) = (a-1) • (-Complex.I) by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr a1),norm_neg,Complex.norm_I,mul_one]; ring
  have e₃ : ‖(right ha hb).w-Complex.I‖ ≤ 2*b := by
    have eq : (right ha hb).w-Complex.I =
        -((right ha hb).u-0 + ((right ha hb).v-(-Complex.I))) := by
      unfold Forest.w; abel
    rw [eq,norm_neg]
    apply (norm_add_le _ _).trans
    rw [e₁,e₂]; linarith
  have z : support (range γ) 0 = 0 := by
    obtain ⟨x,_,e⟩ := support_attained (isCompact_range γ.continuous)
      (range_nonempty _) 0
    rw [← e,dot_comm,dot_zero]
  have h₁ := direction_delta hg (right ha hb).u 0 q hq
  have h₂ := direction_delta hg (right ha hb).v (-Complex.I) q hq
  have h₃ := direction_delta hg (right ha hb).w Complex.I q hq
  rw [e₁,mul_zero,z,sub_zero] at h₁
  rw [e₂,mul_neg] at h₂
  rw [abs_le] at h₁ h₂ h₃
  unfold Forest.phi breadth
  rw [abs_le]; constructor <;> linarith

theorem thin_score (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1)
    {γ : Curve} (hg : γ ∈ normalized) :
    |(right ha hb).m (range γ) - width (range γ)| ≤ 2*b := by
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  obtain ⟨q,hq,eq,bq⟩ := (right ha hb).minimum h e
  obtain ⟨r,hr,er,br⟩ := width_min h e
  have h₁ := abs_le.mp (thin_window ha hb hab hg hq)
  have c := br (q*Complex.I) (by simp [norm_mul,hq])
  have hs : ‖r*(-Complex.I)‖ = 1 := by simp [norm_mul,hr]
  have h₂ := abs_le.mp (thin_window ha hb hab hg hs)
  rw [mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one] at h₂
  rw [abs_le]; constructor <;> linarith [bq _ hs]

theorem thin_D (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1) :
    |(right ha hb).D - D₀| ≤ 2*b := by
  obtain ⟨γ,hg,eq,bg⟩ := (right ha hb).maximum
  obtain ⟨η,he,ee,be⟩ := maximum_width
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (thin_score ha hb hab hg),
    abs_le.mp (thin_score ha hb hab he),bg η he,be γ hg]

theorem angle_lipschitz (θ φ : ℝ)
    (a₁ : 0 < Real.cos θ) (b₁ : 0 < Real.sin θ)
    (a₂ : 0 < Real.cos φ) (b₂ : 0 < Real.sin φ) :
    |(right a₁ b₁).D - (right a₂ b₂).D| ≤ Real.sqrt 2 * |θ-φ| := by
  refine ((right a₁ b₁).stability (right a₂ b₂)).trans ?_
  let x := Real.sin θ - Real.sin φ
  let y := Real.cos θ - Real.cos φ
  have b : ‖cis θ - cis φ‖ ≤ |θ-φ| := by
    simpa [arcAt,dist_eq_norm] using dist_arcAt_le 0 1 φ θ
  have sq : ‖cis θ-cis φ‖^2 = y^2+x^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,cis_re,
      cis_im,x,y]; ring
  have tri : |x| + |y| ≤ Real.sqrt 2 * ‖cis θ-cis φ‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq]
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  unfold Forest.discrepancy
  have id : (right a₁ b₁).w-(right a₂ b₂).w =
      -(((right a₁ b₁).u-(right a₂ b₂).u)+((right a₁ b₁).v-(right a₂ b₂).v)) := by
    unfold Forest.w; abel
  rw [id,norm_neg]
  obtain ⟨u,v,_,_⟩ := normals a₁ b₁
  obtain ⟨u',v',_,_⟩ := normals a₂ b₂
  rw [u,u',v,v',← sub_smul,← sub_smul]
  have d := norm_add_le (x • (-1 : ℂ)) (y • (-Complex.I))
  simp only [norm_smul,Real.norm_eq_abs,norm_neg,norm_one,Complex.norm_I,mul_one] at d ⊢
  exact le_trans (by change (|x|+|y|+‖x • (-1 : ℂ)+y • (-Complex.I)‖)/2 ≤ |x|+|y|; linarith)
    (tri.trans (mul_le_mul_of_nonneg_left b (by positivity)))

end Bellman.Specialization
