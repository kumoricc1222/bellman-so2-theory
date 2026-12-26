import Bellman.RightPilot.Arc25.Cell
import Bellman.RightPilot.Arc25.System
import Bellman.RightPilot.Arc25.Contraction

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Cell

def mid (a : GridInterval) : ℚ := (a.rational.lo+a.rational.hi)/2
def rad (a : GridInterval) : ℚ := (a.rational.hi-a.rational.lo)/2

theorem mid_rad {a : GridInterval} {x : ℝ} :
    a.Contains x ↔ |x-(mid a:ℝ)| ≤ (rad a:ℝ) := by
  unfold mid rad GridInterval.Contains RationalInterval.Contains
  push_cast
  rw [abs_le]
  constructor
  · rintro ⟨h,k⟩; constructor <;> linarith only [h,k]
  · rintro ⟨h,k⟩; constructor <;> linarith only [h,k]

def sides (c : Cell) : Fin 3 → GridInterval := ![c.P,c.Q,c.R]
def centerBoxes (c : Cell) (i : Fin 3) := GridInterval.point (mid (c.sides i))
def radii (c : Cell) (i : Fin 3) := rad (c.sides i)
noncomputable def center (c : Cell) : Vec := fun i => mid (c.sides i)
noncomputable def domain (c : Cell) := slab c.center (fun i => (c.radii i:ℝ))

theorem center_mem (c : Cell) (i : Fin 3) : (c.centerBoxes i).Contains (c.center i) :=
  GridInterval.point_sound _

theorem domain_iff {c : Cell} {x : Vec} :
    x ∈ c.domain ↔ ∀ i, (c.sides i).Contains (x i) :=
  forall_congr' fun _ => mid_rad.symm

theorem domain_coords {c : Cell} {x : Vec} {z : ℝ} (hz : c.Z.Contains z) :
    x ∈ c.domain ↔ c.Contains z (x 0) (x 1) (x 2) := by
  rw [domain_iff]
  constructor
  · intro h
    exact ⟨hz,h 0,h 1,h 2⟩
  · rintro ⟨_,hp,hq,hr⟩ i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr

def admissible (c : Cell) : Prop :=
  (∀ i, 0 ≤ c.radii i) ∧ 0 ≤ rad c.Z ∧
  0 < c.Z.rational.lo ∧ c.Z.rational.hi < 1/2 ∧
  0 ≤ c.R.rational.lo ∧ c.R.rational.hi ≤ 1

instance (c : Cell) : Decidable c.admissible := by unfold admissible; infer_instance

theorem admissible.range {c : Cell} (h : c.admissible) {z : ℝ} {x : Vec}
    (hz : c.Z.Contains z) (hx : x ∈ c.domain) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ x 2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,a,b,d,e⟩ := h
  have ha := (Rat.cast_lt (K := ℝ)).mpr a
  have hb := (Rat.cast_lt (K := ℝ)).mpr b
  have hd := (Rat.cast_le (K := ℝ)).mpr d
  have he := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at ha hb hd he
  have hr : c.R.Contains (x 2) := domain_iff.mp hx 2
  exact ⟨⟨ha.trans_le hz.1,hz.2.trans_lt hb⟩,hd.trans hr.1,hr.2.trans he⟩

theorem lift_unique {c : Cell} (h : c.admissible) {z : ℝ} (hz : c.Z.Contains z)
    (hroot : ∃! x, x ∈ c.domain ∧ system z x = 0) :
    ∃! x : Vec, c.Contains z (x 0) (x 1) (x 2) ∧ Root z (x 0) (x 1) (x 2) := by
  have eq (x : Vec) : (x ∈ c.domain ∧ system z x = 0) ↔
      (c.Contains z (x 0) (x 1) (x 2) ∧ Root z (x 0) (x 1) (x 2)) := by
    rw [← domain_coords hz]
    apply and_congr_right
    intro hx
    obtain ⟨a,b⟩ := h.range hz hx
    exact scalar_iff a b
  exact (existsUnique_congr eq).mp hroot

end Bellman.RightPilot.Arc25.Cell
