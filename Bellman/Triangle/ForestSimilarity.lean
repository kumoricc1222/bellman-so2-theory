import Bellman.Triangle.Existence

open Set Bellman.SO2
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General

def simPoint (c : ℝ) (q t p : ℂ) : ℂ := c • (q*p) + t

private theorem det_mul (q x y : ℂ) : det (q*x) (q*y) = ‖q‖^2 * det x y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [det, Complex.mul_re, Complex.mul_im]
  ring

private theorem simPoint_sub (c : ℝ) (q t x y : ℂ) :
    simPoint c q t x - simPoint c q t y = c • (q*(x-y)) := by
  unfold simPoint
  rw [mul_sub, smul_sub]
  abel

private theorem det_smul (c : ℝ) (x y : ℂ) : det (c • x) (c • y) = c^2 * det x y := by
  simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem simPoint_det (c : ℝ) {q : ℂ} (hq : ‖q‖ = 1) (t x y z : ℂ) :
    det (simPoint c q t y - simPoint c q t x) (simPoint c q t z - simPoint c q t x) =
      c^2 * det (y-x) (z-x) := by
  rw [simPoint_sub, simPoint_sub, det_smul, det_mul, hq, one_pow, one_mul]

def Forest.similar (T : Forest) (c : ℝ) (hc : 0 < c) (q t : ℂ) (hq : ‖q‖ = 1) : Forest where
  A := simPoint c q t T.A
  B := simPoint c q t T.B
  C := simPoint c q t T.C
  ccw := by rw [simPoint_det c hq]; exact mul_pos (sq_pos_of_pos hc) T.pos

theorem Forest.similar_R (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1) :
    (T.similar c hc q t hq).R = c^2 * T.R :=
  simPoint_det c hq t T.A T.B T.C

private theorem j_mul (q x : ℂ) : J (q*x) = q * J x := by
  apply Complex.ext <;> simp only [J, Complex.mul_re, Complex.mul_im] <;> ring

private theorem j_smul (c : ℝ) (x : ℂ) : J (c • x) = c • J x := by
  apply Complex.ext <;> simp only [J, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

theorem Forest.similar_normals (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1) :
    let U := T.similar c hc q t hq
    U.u = c • (q*T.u) ∧ U.v = c • (q*T.v) ∧ U.w = c • (q*T.w) := by
  dsimp
  have hu : (T.similar c hc q t hq).u = c • (q*T.u) := by
    change J (simPoint c q t T.C - simPoint c q t T.A) = _
    rw [simPoint_sub, j_smul, j_mul]
    rfl
  have hv : (T.similar c hc q t hq).v = c • (q*T.v) := by
    change -J (simPoint c q t T.B - simPoint c q t T.A) = _
    rw [simPoint_sub, j_smul, j_mul]
    simp only [Forest.v, mul_neg, smul_neg]
  refine ⟨hu,hv,?_⟩
  change -((T.similar c hc q t hq).u + (T.similar c hc q t hq).v) = _
  rw [hu,hv]
  change -(c • (q*T.u) + c • (q*T.v)) = c • (q * (-(T.u+T.v)))
  rw [mul_neg, mul_add, smul_neg, smul_add]


private theorem support_smul_dir {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    (n : ℂ) {c : ℝ} (hc : 0 ≤ c) : support S (c • n) = c * support S n := by
  apply le_antisymm
  · apply support_le e
    intro x hx
    rw [smul_dot]
    exact mul_le_mul_of_nonneg_left (dot_le_support h hx n) hc
  · obtain ⟨x,hx,he⟩ := support_attained h e n
    have := dot_le_support h hx (c • n)
    rwa [smul_dot,he] at this

theorem Forest.similar_phi (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1)
    {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) (r : ℂ) :
    (T.similar c hc q t hq).phi S r = c * T.phi S (r*q) := by
  obtain ⟨hu,hv,hw⟩ := T.similar_normals hc hq (t := t)
  have eq (n : ℂ) : r * (c • (q*n)) = c • ((r*q)*n) := by
    rw [mul_smul_comm, mul_assoc]
  simp only [Forest.phi,hu,hv,hw,eq,support_smul_dir h e _ hc.le]
  ring

theorem Forest.similar_m (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1)
    {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    (T.similar c hc q t hq).m S = c * T.m S := by
  let U := T.similar c hc q t hq
  have heq (r : ℂ) : U.phi S r = c * T.phi S (r*q) := T.similar_phi hc hq h e r
  apply le_antisymm
  · obtain ⟨r,hr,er,_⟩ := T.minimum h e
    have hqr : ‖r * conj q‖ = 1 := by simp [norm_mul,hr,hq]
    have eq : r * conj q * q = r := by rw [mul_assoc,mul_comm (conj q),unit_mul_conj hq,mul_one]
    have b := (U.le_m h e _).mp le_rfl (r * conj q) hqr
    rwa [heq,eq,er] at b
  · apply (U.le_m h e _).mpr
    intro r hr
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      ((T.le_m h e _).mp le_rfl _ (by simp [norm_mul,hr,hq])) hc.le

theorem Forest.similar_D (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1) :
    (T.similar c hc q t hq).D = c * T.D := by
  let U := T.similar c hc q t hq
  obtain ⟨γ,hγ,eγ,bγ⟩ := T.maximum
  obtain ⟨η,hη,eη,bη⟩ := U.maximum
  have hm (ξ : Curve) : U.m (range ξ) = c * T.m (range ξ) :=
    T.similar_m hc hq (isCompact_range ξ.continuous) (range_nonempty _)
  change U.D = c * T.D
  apply le_antisymm
  · rw [← eη, hm]
    exact mul_le_mul_of_nonneg_left (bγ η hη) hc.le
  · rw [← eγ, ← hm]
    exact bη γ hγ

theorem Forest.similar_E (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1) :
    (T.similar c hc q t hq).E = c * T.E := by
  rw [(T.similar c hc q t hq).existence.2.1, T.similar_R hc hq,
    T.similar_D hc hq, T.existence.2.1]
  field_simp [hc.ne', T.existence.1.ne'] <;> ring


private def simAffine (c : ℝ) (q t : ℂ) : ℂ →ᵃ[ℝ] ℂ := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun p => c • (q*p)
      map_add' := by intro x y; rw [mul_add, smul_add]
      map_smul' := by intro r x; simp [mul_smul_comm, smul_smul, mul_comm] <;> ring }
  exact AffineMap.mk' (simPoint c q t) L 0 (by
    intro p
    change simPoint c q t p = L (p - 0) + simPoint c q t 0
    simp [L, simPoint])

private theorem simAffine_apply (c : ℝ) (q t p : ℂ) :
    simAffine c q t p = simPoint c q t p := rfl

theorem Forest.similar_K (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ} (hq : ‖q‖ = 1) :
    (T.similar c hc q t hq).K = simPoint c q t '' T.K := by
  change convexHull ℝ {simPoint c q t T.A, simPoint c q t T.B, simPoint c q t T.C} = _
  have hi : simAffine c q t '' ({T.A,T.B,T.C} : Set ℂ) =
      {simPoint c q t T.A, simPoint c q t T.B, simPoint c q t T.C} := by
    ext p
    simp [simAffine_apply, eq_comm]
  rw [← hi, ← (simAffine c q t).image_convexHull]
  rfl

theorem Forest.similar_m_image (T : Forest) {c : ℝ} (hc : 0 < c) {q t : ℂ}
    (hq : ‖q‖ = 1) {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty) :
    (T.similar c hc q t hq).m (simPoint c q t '' S) = c^2 * T.m S := by
  have h' : IsCompact (simPoint c q t '' S) :=
    h.image (by unfold simPoint; fun_prop)
  rw [T.similar_m hc hq h' (e.image _)]
  rw [show simPoint c q t = (fun p => c • (q*p)+t) from rfl, T.similarity h e hq t hc.le]
  ring

end Bellman.General



