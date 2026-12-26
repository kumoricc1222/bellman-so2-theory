import Bellman.SO2.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! The S29 endpoint and exact scalar bounds for the six boundary orientations. -/

namespace Bellman.SO2.S29

def Q (z : ℝ) : ℝ := 1 + 8 * z

noncomputable def D (z : ℝ) : ℝ := Real.sqrt (Q z)

noncomputable def segmentLength (z : ℝ) : ℝ := legB z / D z

def endpointPolynomial (z : ℝ) : ℝ :=
  512 * z ^ 3 - 128 * z ^ 2 - 23 * z - 1

theorem endpointPolynomial_strictMono :
    StrictMonoOn endpointPolynomial (Set.Ici (3 / 8 : ℝ)) := by
  intro x hx y hy hxy
  let X := x - 3 / 8
  let Y := y - 3 / 8
  have hx' : 0 ≤ X := sub_nonneg.2 hx
  have hy' : 0 ≤ Y := sub_nonneg.2 hy
  have hfactor :
      endpointPolynomial y - endpointPolynomial x =
        (y - x) * (97 + 448 * (X + Y) + 512 * (X^2 + X * Y + Y^2)) := by
    dsimp [endpointPolynomial, X, Y]
    ring
  have hpos : 0 < y - x := sub_pos.mpr hxy
  apply sub_pos.mp
  rw [hfactor]
  positivity

theorem endpoint_existsUnique :
    ∃! z : ℝ, z ∈ Set.Icc (3 / 8 : ℝ) (2 / 5) ∧ endpointPolynomial z = 0 := by
  have hc : Continuous endpointPolynomial := by unfold endpointPolynomial; fun_prop
  have hn : endpointPolynomial (3 / 8) < 0 := by norm_num [endpointPolynomial]
  have hp : 0 < endpointPolynomial (2 / 5) := by norm_num [endpointPolynomial]
  have hzero : (0 : ℝ) ∈ Set.Icc (endpointPolynomial (3 / 8)) (endpointPolynomial (2 / 5)) :=
    ⟨hn.le, hp.le⟩
  obtain ⟨z, hz, h⟩ := intermediate_value_Icc (by norm_num : (3 / 8 : ℝ) ≤ 2 / 5)
    hc.continuousOn hzero
  refine ⟨z, ⟨hz, h⟩, ?_⟩
  intro x hx
  exact endpointPolynomial_strictMono.injOn hx.1.1 hz.1 (hx.2.trans h.symm)

/-- The exact endpoint called e₂₈ in the atlas. -/
noncomputable def e28 : ℝ := Classical.choose (ExistsUnique.exists endpoint_existsUnique)

theorem e28_spec : e28 ∈ Set.Icc (3 / 8 : ℝ) (2 / 5) ∧ endpointPolynomial e28 = 0 :=
  Classical.choose_spec (ExistsUnique.exists endpoint_existsUnique)

theorem e28_mem_Ioo : e28 ∈ Set.Ioo (3 / 8 : ℝ) (2 / 5) := by
  have hlo : endpointPolynomial (3 / 8) < 0 := by norm_num [endpointPolynomial]
  have hhi : 0 < endpointPolynomial (2 / 5) := by norm_num [endpointPolynomial]
  refine ⟨lt_of_le_of_ne e28_spec.1.1 ?_, lt_of_le_of_ne e28_spec.1.2 ?_⟩
  · intro h
    exact hlo.ne (h ▸ e28_spec.2)
  · intro h
    exact hhi.ne' (h ▸ e28_spec.2)

theorem endpointPolynomial_nonneg {z : ℝ} (hz : e28 ≤ z) : 0 ≤ endpointPolynomial z := by
  have he := e28_spec
  rw [← he.2]
  exact endpointPolynomial_strictMono.monotoneOn he.1.1 (he.1.1.trans hz) hz

theorem Q_pos {z : ℝ} (hz : 0 ≤ z) : 0 < Q z := by unfold Q; positivity

theorem D_pos {z : ℝ} (hz : 0 ≤ z) : 0 < D z := Real.sqrt_pos.2 (Q_pos hz)

theorem D_sq {z : ℝ} (hz : 0 ≤ z) : D z ^ 2 = Q z := Real.sq_sqrt (Q_pos hz).le

private theorem first_horizontal_gap {z : ℝ} (hz : 3 / 8 ≤ z) :
    (1 - z) * Q z ^ 3 ≤ z * (7 + 20 * z)^2 := by
  let w := z - 3 / 8
  have hw : 0 ≤ w := sub_nonneg.mpr hz
  have heq : z * (7 + 20 * z)^2 - (1 - z) * Q z ^ 3 =
      512 * w^4 + 848 * w^3 + 634 * w^2 + (1007 / 4) * w + 1243 / 32 := by
    dsimp [Q, w]
    ring
  apply sub_nonneg.mp
  rw [heq]
  positivity

private theorem first_vertical_gap {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Q z ^ 3 ≤ (1 + 26 * z)^2 := by
  have h1 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have heq : (1 + 26 * z)^2 - Q z ^ 3 = 4 * z * (1 - z) * (128 * z + 7) := by
    unfold Q
    ring
  apply sub_nonneg.mp
  rw [heq]
  positivity

private theorem second_horizontal_gap {z : ℝ} (hz : 3 / 8 ≤ z) :
    (1 - z) * Q z ^ 2 ≤ (9 * z)^2 := by
  let w := z - 3 / 8
  have hw : 0 ≤ w := sub_nonneg.mpr hz
  have heq : (9 * z)^2 - (1 - z) * Q z ^ 2 =
      64 * w^3 + 105 * w^2 + (147 / 4) * w + 89 / 64 := by
    dsimp [Q, w]
    ring
  apply sub_nonneg.mp
  rw [heq]
  positivity

private theorem second_vertical_gap {z : ℝ} (hz0 : 3 / 8 ≤ z) (hz1 : z ≤ 1 / 2) :
    Q z ^ 2 ≤ 100 * z := by
  have h1 : 0 ≤ (1 / 2 : ℝ) - z := sub_nonneg.mpr hz1
  have h2 : 0 ≤ 52 * z - 1 := by linarith only [hz0]
  have h0 : 0 ≤ z := by linarith only [hz0]
  have heq : 100 * z - Q z ^ 2 = 64 * z * (1 / 2 - z) + (52 * z - 1) := by
    unfold Q
    ring
  apply sub_nonneg.mp
  rw [heq]
  positivity

theorem first_horizontal {z : ℝ} (hz0 : 3 / 8 ≤ z) (hz1 : z ≤ 1 / 2) :
    legA z * Q z * D z ≤ legB z * (7 + 20 * z) := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have ha : z ≤ 1 := by linarith only [hz1]
  have hq := (Q_pos hz).le
  have hd := (D_pos hz).le
  apply (sq_le_sq₀ (by unfold legA; positivity) (by unfold legB; positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, legA_sq ha, legB_sq hz, D_sq hz]
  convert first_horizontal_gap hz0 using 1; ring

theorem first_vertical {z : ℝ} (hz0 : 3 / 8 ≤ z) (hz1 : z ≤ 1 / 2) :
    legA z * Q z * D z ≤ legA z * (1 + 26 * z) := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have ha : z ≤ 1 := by linarith only [hz1]
  have hq := (Q_pos hz).le
  have hd := (D_pos hz).le
  have h : Q z * D z ≤ 1 + 26 * z := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, D_sq hz]
    exact first_vertical_gap hz ha
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem first_diagonal {z : ℝ} (hz0 : e28 ≤ z) :
    legA z * Q z * D z ≤ legA z * legB z * (1 + 32 * z) := by
  have hz : 0 ≤ z := by linarith only [e28_spec.1.1, hz0]
  have hq := (Q_pos hz).le
  have hd := (D_pos hz).le
  have h : Q z * D z ≤ legB z * (1 + 32 * z) := by
    apply (sq_le_sq₀ (by positivity) (by unfold legB; positivity)).mp
    rw [mul_pow, mul_pow, legB_sq hz, D_sq hz]
    have hp := endpointPolynomial_nonneg hz0
    unfold endpointPolynomial at hp
    unfold Q
    linarith only [hp]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem second_horizontal {z : ℝ} (hz0 : 3 / 8 ≤ z) (hz1 : z ≤ 1 / 2) :
    legA z * Q z * D z ≤ 9 * z * D z := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have ha : z ≤ 1 := by linarith only [hz1]
  have hq := (Q_pos hz).le
  apply mul_le_mul_of_nonneg_right _ (D_pos hz).le
  apply (sq_le_sq₀ (by unfold legA; positivity) (by positivity)).mp
  rw [mul_pow, legA_sq ha]
  exact second_horizontal_gap hz0

theorem second_vertical {z : ℝ} (hz0 : 3 / 8 ≤ z) (hz1 : z ≤ 1 / 2) :
    legA z * Q z * D z ≤ 10 * legA z * legB z * D z := by
  have hz : 0 ≤ z := by linarith only [hz0]
  apply mul_le_mul_of_nonneg_right _ (D_pos hz).le
  have h : Q z ≤ 10 * legB z := by
    apply (sq_le_sq₀ (Q_pos hz).le (by unfold legB; positivity)).mp
    rw [mul_pow, legB_sq hz]
    norm_num
    exact second_vertical_gap hz0 hz1
  calc
    legA z * Q z ≤ legA z * (10 * legB z) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = 10 * legA z * legB z := by ring

end Bellman.SO2.S29
