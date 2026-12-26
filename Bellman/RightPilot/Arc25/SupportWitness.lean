import Bellman.RightPilot.Arc25.Atoms

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- The six physical directions in manuscript order, before applying `frame`. -/
def witnessDirs (z : ℝ) : Fin 6 → ℂ :=
  ![1, -vq (legA z) (legB z), -j (legA z) (legB z),
    -qa (legA z) (legB z), ⟨0,legB z⟩, 1]

/-- Actual support witnesses. The first and last points lie on the same
positive-real supporting face. No chronological ordering is imposed. -/
structure SupportWitness (z : ℝ) (K : Set ℂ) (x : Fin 6 → ℂ) : Prop where
  mem : ∀ i, physical z (x i) ∈ K
  maximal : ∀ i y, y ∈ K → dot (frame z (witnessDirs z i)) y ≤
    dot (frame z (witnessDirs z i)) (physical z (x i))

private theorem frame_dot {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (v w : ℂ) :
    dot (frame z v) (physical z w) = S28.radius z * dot v w := by
  unfold physical
  rw [dot_smul]
  congr 1
  unfold dot frame
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination (v.re*w.re+v.im*w.im) * (legs_sq hz.1 hz.2)

private theorem frame_one {z : ℝ} : frame z 1 = normal (legA z) (legB z) := by
  apply Complex.ext <;> simp [frame,normal,Complex.mul_re,Complex.mul_im]


private theorem frame_A1 {z : ℝ} (_hz : z ∈ Icc (0:ℝ) 1) :
    legB z • (firstNormal (legA z) (legB z) * frame z 1) =
      frame z (-vq (legA z) (legB z)) := by
  apply Complex.ext <;> simp [frame,firstNormal,vq,Complex.mul_re,Complex.mul_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

private theorem frame_A2 {z : ℝ} (_hz : z ∈ Icc (0:ℝ) 1) :
    legA z • (secondNormal (legA z) (legB z) * frame z 1) =
      frame z (-qa (legA z) (legB z)) := by
  apply Complex.ext <;> simp [frame,secondNormal,qa,Complex.mul_re,Complex.mul_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

private theorem frame_B1 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    legB z • (firstNormal (legA z) (legB z) * frame z (-j (legA z) (legB z))) =
      frame z ⟨0,legB z⟩ := by
  apply Complex.ext <;> simp only [frame,firstNormal,j,Complex.mul_re,Complex.mul_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im]
  · linear_combination (legA z * legB z) * (legs_sq hz.1 hz.2)
  · linear_combination -(legB z)^2 * (legs_sq hz.1 hz.2)

private theorem frame_B2 {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    secondNormal (legA z) (legB z) * frame z (-j (legA z) (legB z)) =
      frame z 1 := by
  apply Complex.ext <;> simp only [frame,secondNormal,j,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im]
  · linear_combination (legB z) * (legs_sq hz.1 hz.2)
  · linear_combination (legA z) * (legs_sq hz.1 hz.2)

private theorem support_term {z w : ℝ} {K : Set ℂ} {x : Fin 6 → ℂ}
    (hz : z ∈ Icc (0:ℝ) 1) (hw : 0 < w) (h : SupportWitness z K x)
    (i : Fin 6) (v : ℂ) (he : w • v = frame z (witnessDirs z i)) :
    w * support K v = S28.radius z * dot (witnessDirs z i) (x i) := by
  have hm : ∀ y ∈ K, dot v y ≤ dot v (physical z (x i)) := by
    intro y hy
    have hh := h.maximal i y hy
    rw [← he, smul_dot, smul_dot] at hh
    exact (mul_le_mul_iff_of_pos_left hw).mp hh
  have hs : support K v = dot v (physical z (x i)) := by
    apply le_antisymm (support_le ⟨_,h.mem i⟩ hm)
    exact le_csSup ⟨_, by rintro _ ⟨y,hy,rfl⟩; exact hm y hy⟩
      (mem_image_of_mem _ (h.mem i))
  rw [hs, ← smul_dot, he, frame_dot hz]

private theorem witness_same {z : ℝ} {K : Set ℂ} {x : Fin 6 → ℂ}
    (hz : z ∈ Ioo (0:ℝ) 1) (h : SupportWitness z K x) : (x 0).re = (x 5).re := by
  have h₁ := h.maximal 0 _ (h.mem 5)
  have h₂ := h.maximal 5 _ (h.mem 0)
  have he : witnessDirs z 0 = (1:ℂ) := rfl
  have hf : witnessDirs z 5 = (1:ℂ) := rfl
  rw [he, frame_dot ⟨hz.1.le,hz.2.le⟩, frame_dot ⟨hz.1.le,hz.2.le⟩] at h₁
  rw [hf, frame_dot ⟨hz.1.le,hz.2.le⟩, frame_dot ⟨hz.1.le,hz.2.le⟩] at h₂
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  have h₁' := (mul_le_mul_iff_of_pos_left hr).mp h₁
  have h₂' := (mul_le_mul_iff_of_pos_left hr).mp h₂
  simp [dot] at h₁' h₂'
  linarith

/-- Physical support bounds at two rotations give the two atomic bounds.
The radius is the conversion from the normalized manuscript coordinates. -/
theorem atomic_bounds_of_support {z m : ℝ} {K : Set ℂ} {x : Fin 6 → ℂ}
    (hz : z ∈ Ioo (0:ℝ) 1) (_hK : Bornology.IsBounded K)
    (h : SupportWitness z K x)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v) :
    m / S28.radius z ≤ atomicA z x ∧ m / S28.radius z ≤ atomicB z x := by
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  have ha := legA_pos hz.2
  have hb := legB_pos hz.1
  have hsame := witness_same hz h
  have h1 : ‖frame z 1‖ = 1 := by rw [norm_frame hz', norm_one]
  have h2 : ‖frame z (-j (legA z) (legB z))‖ = 1 := by
    rw [norm_frame hz', norm_neg]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [j]
    nlinarith only [legs_sq hz.1.le hz.2.le]
  have a1 := support_term hz' hb h 1 _ (frame_A1 hz')
  have a2 := support_term hz' ha h 3 _ (frame_A2 hz')
  have b1 := support_term hz' hb h 4 _ (frame_B1 hz')
  have b2' := support_term (w := 1) hz' (by norm_num) h 0
    (secondNormal (legA z) (legB z) * frame z (-j (legA z) (legB z)))
    (by simpa [witnessDirs] using frame_B2 hz')
  have b2 : legA z * support K (secondNormal (legA z) (legB z) * frame z (-j (legA z) (legB z))) =
      S28.radius z * (legA z * dot (witnessDirs z 0) (x 0)) := by
    simp only [one_mul] at b2'
    rw [b2']
    ring
  have a0 := support_term (w := 1) hz' (by norm_num) h 0 (frame z 1) (by simp [witnessDirs])
  have b0 := support_term (w := 1) hz' (by norm_num) h 2
    (frame z (-j (legA z) (legB z))) (by simp [witnessDirs])
  have l1 := hl _ h1
  have l2 := hl _ h2
  rw [supportCost] at l1 l2
  simp only [one_mul] at a0 b0
  constructor
  · apply (div_le_iff₀ hr).2
    unfold atomicA
    rw [min_eq_left (le_of_eq hsame)]
    simp [witnessDirs,dot,Complex.neg_re,Complex.neg_im] at a0 a1 a2
    unfold dot
    linarith only [l1,a0,a1,a2]
  · apply (div_le_iff₀ hr).2
    unfold atomicB
    rw [min_eq_left (le_of_eq hsame)]
    rw [b1,b2,b0] at l2
    convert l2 using 1 <;> simp [witnessDirs,dot,Complex.neg_re,Complex.neg_im] <;> ring

private theorem support_frame {z : ℝ} {K : Set ℂ} {d x : ℂ}
    (hz : z ∈ Icc (0:ℝ) 1) (hx : physical z x ∈ K)
    (hm : ∀ y ∈ K, dot (frame z d) y ≤ dot (frame z d) (physical z x)) :
    support K (frame z d) = S28.radius z * dot d x := by
  rw [← frame_dot hz]
  apply le_antisymm (support_le ⟨_,hx⟩ hm)
  exact le_csSup ⟨_, by rintro _ ⟨y,hy,rfl⟩; exact hm y hy⟩ (mem_image_of_mem _ hx)

private theorem normal_frames {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (δ : ℝ) :
    firstNormal (legA z) (legB z) * frame z (firstNormal (legA z) (legB z) * u δ) =
      frame z (u δ) ∧
    secondNormal (legA z) (legB z) * frame z (firstNormal (legA z) (legB z) * u δ) =
      frame z (n δ) := by
  have hab := legs_sq hz.1 hz.2
  constructor <;> apply Complex.ext <;>
    simp only [frame,firstNormal,secondNormal,n,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  all_goals
    have hr := congrArg (fun x : ℝ => (u δ).re*x) hab
    have hi := congrArg (fun x : ℝ => (u δ).im*x) hab
    dsimp only at hr hi
    have hrr := congrArg (fun x : ℝ => legA z * (u δ).re*x) hab
    have hri := congrArg (fun x : ℝ => legA z * (u δ).im*x) hab
    have hir := congrArg (fun x : ℝ => legB z * (u δ).re*x) hab
    have hii := congrArg (fun x : ℝ => legB z * (u δ).im*x) hab
    dsimp only at hrr hri hir hii
    have h1 := congrArg (fun x : ℝ => (legA z)^2 * (u δ).re*x) hab
    have h2 := congrArg (fun x : ℝ => (legA z)^2 * (u δ).im*x) hab
    have h3 := congrArg (fun x : ℝ => (legB z)^2 * (u δ).re*x) hab
    have h4 := congrArg (fun x : ℝ => (legB z)^2 * (u δ).im*x) hab
    have h5 := congrArg (fun x : ℝ => legA z * legB z * (u δ).re*x) hab
    have h6 := congrArg (fun x : ℝ => legA z * legB z * (u δ).im*x) hab
    dsimp only at h1 h2 h3 h4 h5 h6
    nlinarith only [hab,hr,hi,hrr,hri,hir,hii,h1,h2,h3,h4,h5,h6]

/-- A rotating support lower bound applies to every angle and to any three
actual maximizers in its three source directions. -/
theorem score_of_support {z m δ : ℝ} {K : Set ℂ} {X Y H : ℂ}
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v)
    (hx : physical z X ∈ K) (hy : physical z Y ∈ K) (hh : physical z H ∈ K)
    (hX : ∀ y ∈ K, dot (frame z (u δ)) y ≤ dot (frame z (u δ)) (physical z X))
    (hY : ∀ y ∈ K, dot (frame z (n δ)) y ≤ dot (frame z (n δ)) (physical z Y))
    (hH : ∀ y ∈ K, dot (frame z (firstNormal (legA z) (legB z) * u δ)) y ≤
      dot (frame z (firstNormal (legA z) (legB z) * u δ)) (physical z H)) :
    m / S28.radius z ≤ score z δ X Y H := by
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  have hr : 0 < S28.radius z := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  let v := frame z (firstNormal (legA z) (legB z) * u δ)
  have hf : ‖firstNormal (legA z) (legB z)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [firstNormal]
    nlinarith only [legs_sq hz.1.le hz.2.le]
  have hv : ‖v‖ = 1 := by rw [show v = _ from rfl, norm_frame hz', norm_mul, hf]; simp [u]
  have hv1 : firstNormal (legA z) (legB z) * v = frame z (u δ) := (normal_frames hz' δ).1
  have hv2 : secondNormal (legA z) (legB z) * v = frame z (n δ) := (normal_frames hz' δ).2
  have h1 := support_frame hz' hx hX
  have h2 := support_frame hz' hy hY
  have h3 := support_frame hz' hh hH
  have he : firstNormal (legA z) (legB z) * u δ =
      -(((legB z : ℝ) : ℂ)*u δ + ((legA z : ℝ) : ℂ)*n δ) := by
    apply Complex.ext <;> simp only [firstNormal,n,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im] <;> ring
  have hl' := hl v hv
  unfold supportCost at hl'
  rw [hv1,hv2,h1,h2,h3] at hl'
  apply (div_le_iff₀ hr).2
  unfold score
  rw [he] at hl'
  simp only [neg_dot,add_dot,smul_dot,← Complex.real_smul] at hl'
  simp only [dot_sub]
  nlinarith only [hl']

end
end Bellman.RightPilot.Arc25.Gap
