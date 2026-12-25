import Bellman.Triangle.Escape
import Bellman.SO2.Harmonic
import Bellman.Certification.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Bellman.SO2
open scoped NNReal
noncomputable section
namespace Bellman.Certification

theorem common_contraction {P E : Type*} [NormedAddCommGroup E]
    (A : E →+ E) (F : P → E → E) (p : P) {S : Set E} {k : ℝ≥0}
    (hk : k < 1) (h : LipschitzOnWith k (newtonStep A F p) S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (fx : F p x = 0) (fy : F p y = 0) : x = y := by
  have b := h.dist_le_mul x hx y hy
  simp only [newtonStep,fx,fy,map_zero,sub_zero] at b
  have a : (k : ℝ) < 1 := by exact_mod_cast hk
  by_contra e
  exact (not_lt_of_ge b) (by simpa using mul_lt_mul_of_pos_right a (dist_pos.mpr e))

theorem cover_roots {P E ι : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : P → E → E} (B : ι → RootBox F) (S : Set P)
    (cover : ∀ p ∈ S, ∃ i, p ∈ (B i).parameters) :
    ∀ p ∈ S, ∃ i, p ∈ (B i).parameters ∧ ∃! x, x ∈ (B i).box ∧ F p x = 0 := by
  intro p hp
  obtain ⟨i,h⟩ := cover p hp
  exact ⟨i,h,(B i).existsUnique h⟩

theorem interpolate (A B l r t : ℝ) (hl : l < r) (hr : r-l < Real.pi) :
    A*Real.cos t+B*Real.sin t =
    Real.sin (r-t)/Real.sin (r-l)*(A*Real.cos l+B*Real.sin l) +
    Real.sin (t-l)/Real.sin (r-l)*(A*Real.cos r+B*Real.sin r) := by
  have hd := (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hr).ne'
  field_simp
  simp only [Real.sin_sub]
  ring

theorem weights {l r t : ℝ} (hl : l < r) (hr : r-l < Real.pi) (ht : t ∈ Icc l r) :
    let x := Real.sin (r-t)/Real.sin (r-l)
    let y := Real.sin (t-l)/Real.sin (r-l)
    0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ x+y := by
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hr
  have a := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  have b := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1) (by linarith [ht.2])
  refine ⟨div_nonneg a hd.le,div_nonneg b hd.le,?_⟩
  rw [← add_div,le_div_iff₀ hd,one_mul]
  conv_lhs => rw [show r-l = r-t+(t-l) by ring,Real.sin_add]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (t-l)) a)
    (by simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one (r-t)) b)

theorem angle_of_unit {q : ℂ} (hq : ‖q‖ = 1) : cis q.arg = q := by
  simpa [cis,hq] using Complex.norm_mul_exp_arg_mul_I q

end Bellman.Certification
namespace Bellman.General.Forest
open Bellman.Certification
variable (T : Forest)

def witness (x y z q : ℂ) := dot (q*T.u) x + dot (q*T.v) y + dot (q*T.w) z

theorem harmonic (x y z : ℂ) (t : ℝ) :
    T.witness x y z (cis t) =
    T.witness x y z 1 * Real.cos t + T.witness x y z Complex.I * Real.sin t := by
  simp only [witness,dot,Complex.mul_re,Complex.mul_im,cis_re,cis_im,Complex.one_re,
    Complex.one_im,Complex.I_re,Complex.I_im]
  ring

theorem witness_le {S : Set ℂ} (h : IsCompact S) {x y z : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (q : ℂ) :
    T.witness x y z q ≤ T.phi S q :=
  add_le_add (add_le_add (dot_le_support h hx _) (dot_le_support h hy _)) (dot_le_support h hz _)

theorem angular_window {S : Set ℂ} (h : IsCompact S) {x y z : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) {l r t : ℝ}
    (ht : t ∈ Icc l r) (hw : r-l < Real.pi)
    (hl : T.R ≤ T.witness x y z (cis l)) (hr : T.R ≤ T.witness x y z (cis r)) :
    T.R ≤ T.phi S (cis t) := by
  refine le_trans ?_ (T.witness_le h hx hy hz _)
  rw [harmonic] at hl hr ⊢
  exact harmonic_lower T.pos.le ht hw hl hr

theorem angular_escape {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    (cover : ∀ t ∈ Icc (-Real.pi) Real.pi,
      ∃ l r, t ∈ Icc l r ∧ r-l < Real.pi ∧
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, T.R ≤ T.witness x y z (cis l) ∧
          T.R ≤ T.witness x y z (cis r)) : T.escapes S := by
  rw [criterion _ h e,le_m _ h e]
  intro q hq
  obtain ⟨l,r,ht,hw,x,hx,y,hy,z,hz,hl,hr⟩ :=
    cover q.arg ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  simpa only [angle_of_unit hq] using T.angular_window h hx hy hz ht hw hl hr
end Bellman.General.Forest
