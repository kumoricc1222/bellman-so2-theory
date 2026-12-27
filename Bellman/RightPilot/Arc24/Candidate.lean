import Bellman.RightPilot.Arc24.Pairing
import Bellman.RightPilot.Arc24.Path
import Bellman.RightPilot.Arc24.ArcOrder

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc24.Joined
open Arc25 Frame Continue25.Contact
noncomputable section

/-- The geometric construction is meaningful here. No assertion about
the active optimality interval below the threshold is made. -/
def geometric := Icc (207/1000:ℝ) threshold

theorem included {z : ℝ} (hz : z ∈ geometric) : z ∈ interval :=
  ⟨hz.1,hz.2.trans threshold_spec.1.2.le⟩

open scoped Classical in
def lengths (z : ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  if hz : z ∈ interval then (original_unique hz).exists.choose else 0

theorem lengths_spec {z : ℝ} (hz : z ∈ interval) : original z (lengths z) := by
  rw [lengths, dif_pos hz]
  exact (original_unique hz).exists.choose_spec

def χ (z : ℝ) := selected z 0
def r (z : ℝ) := selected z 1
def s (z : ℝ) := endAngle z (r z)
def v (z : ℝ) := (lengths z).1.1
def h (z : ℝ) := (lengths z).1.2.1
def ell (z : ℝ) := (lengths z).1.2.2
def d (z : ℝ) := (lengths z).2
def P (z : ℝ) := v z • U (χ z)
def Q (z : ℝ) := P z + h z • W z (χ z) (r z)
def B (z : ℝ) := Q z + ell z • V z (χ z) (r z)
def C (z : ℝ) := C₀ z (r z) + v z • C₁ z (r z) (U (χ z))
def D (z : ℝ) : ℂ := ⟨0,d z⟩

def candidate (z : ℝ) := Arc24.path z (P z) (Q z) (B z) (C z) (D z) (rad25 z) (r z) (s z)

def mass (z : ℝ) := price z (χ z) (r z) + atom z (χ z) + (r z-s z)/legA z

def value (z : ℝ) := S28.radius z * mass z

theorem normalized_length {z : ℝ} (hz : z ∈ geometric) :
    Arc24.len (P z) (Q z) (B z) (C z) (D z) (rad25 z) (r z) (s z) = mass z := by
  have hi := included hz
  obtain ⟨hz',hr⟩ := ranges hi
  have hc : original z ((v z,h z,ell z),d z) := lengths_spec hi
  obtain ⟨ha,hb,he,hf,hg⟩ := straight_lengths hi hz.2 hc
  have eq := signed_sum (χ := χ z) (v := v z) (h := h z) (ℓ := ell z) (d := d z)
    hz' hr (unit_directions hi) hc
  change ‖P z‖ = v z at ha
  change ‖Q z - P z‖ = h z at hb
  change ‖B z - Q z‖ = ell z at he
  change ‖onArc (C z) (rad25 z) (r z) - B z‖ = Segments.tailR z (χ z) (r z) (v z) (h z) (ell z) at hf
  change ‖D z - onArc (C z) (rad25 z) (s z)‖ = Segments.tailS z (χ z) (r z) (v z) at hg
  change v z + h z + ell z + Segments.tailR z (χ z) (r z) (v z) (h z) (ell z) +
      Segments.tailS z (χ z) (r z) (v z) = price z (χ z) (r z) + atom z (χ z) at eq
  rw [Arc24.len,ha,hb,he,hf,hg,mass,← eq,rad25]
  ring

/-- Exact length of the concrete five-segment, one-arc path in the physical
triangle. Admissibility for every rotation is a separate obligation. -/
theorem candidate_length {z : ℝ} (hz : z ∈ geometric) :
    length (candidate z).toContinuousMap = ENNReal.ofReal (value z) := by
  have hi := included hz
  have hz' := (ranges hi).1
  have hz1 : z < 1 := by linarith only [hz'.2]
  have hρ : 0 ≤ rad25 z := div_nonneg zero_le_one (legA_pos hz1).le
  have hs : s z ≤ r z := (arc_order hi).2.le
  rw [candidate,Arc24.path_length ⟨hz'.1.le,hz1.le⟩ _ _ _ _ _ hρ hs,
    normalized_length hz,value]

theorem candidate_real_length {z : ℝ} (hz : z ∈ geometric) :
    (length (candidate z).toContinuousMap).toReal = value z := by
  have hi := included hz
  have hz' := (ranges hi).1
  have hρ : 0 ≤ rad25 z := div_nonneg zero_le_one (legA_pos (by linarith only [hz'.2])).le
  have hs : 0 ≤ r z - s z := sub_nonneg.mpr (arc_order hi).2.le
  rw [candidate_length hz]
  apply ENNReal.toReal_ofReal
  rw [value, ← normalized_length hz]
  exact mul_nonneg (radius_nonneg _) (by unfold Arc24.len; positivity)

theorem candidate_rectifiable {z : ℝ} (hz : z ∈ geometric) :
    Rectifiable (candidate z).toContinuousMap := by
  rw [Rectifiable,candidate_length hz]
  exact ENNReal.ofReal_ne_top

end
end Bellman.RightPilot.Arc24.Joined
