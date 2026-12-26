import Bellman.RightPilot.Arc25.SharedProfiles

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def P (z : ℝ) := pointP (Atlas.selected z 0) (Atlas.selected z 1)
def B (z : ℝ) := pointB z (Atlas.selected z 0) (Atlas.selected z 1)
def r (z : ℝ) := Atlas.selected z 2
def s (z : ℝ) := endAngle z (r z)
def t (z : ℝ) := legB z / legA z
def lam (z : ℝ) := weight (legA z) (legB z) (t z) (direction (P z)) (u (r z)) (u (s z))
def afterQ (z : ℝ) := u (r z) - (lam z : ℂ) * vq (legA z) (legB z)
def beforeF (z : ℝ) : ℂ := ⟨-eta (direction (P z)),0⟩

/-- Enlarge both halves of each moving window to the full closed
window. Two cuts in the same gap may have different parameters. -/
def firstWindow (z : ℝ) (v : ℂ) : Prop :=
  ∃ δ ∈ Icc (s z) (r z), v = xProfile (t z) (r z) (s z) δ ∨ v = u δ

def lastWindow (z : ℝ) (v : ℂ) : Prop :=
  v = beforeF z ∨ ∃ δ ∈ Icc (s z) (r z), v = qProfile (P z) (t z) (r z) δ

/-- A conservative enclosure of the prefix force after i letters of
TAdpoWBvqJkMertCUysHhF. Constant u_s and u_r are endpoint values
of the first window. The value at 14 is the left endpoint of the last. -/
def Encloses (z : ℝ) (i : Fin 23) (v : ℂ) : Prop :=
  if i.val = 0 ∨ i.val = 22 then v = 0
  else if i.val ≤ 8 then firstWindow z v
  else if i.val = 9 then v = afterQ z
  else if i.val ≤ 13 then v = direction (B z - P z)
  else lastWindow z v

def Compatible (i j : Fin 23) : Prop :=
  i.val ≤ j.val ∧ (i.val = 0 ∨ j.val = 22 ∨ i = j ∨
    (1 ≤ i.val ∧ j.val ≤ 6) ∨ (15 ≤ i.val ∧ j.val ≤ 21))

structure Bounds (z : ℝ) : Prop where
  first : ∀ v, firstWindow z v → ‖v‖ ≤ 1 ∧ ‖v-u (s z)‖ ≤ 1/2
  last : ∀ v, lastWindow z v → ‖v‖ ≤ 1 ∧ ‖v-direction (P z)‖ ≤ 1/2
  post : ‖afterQ z‖ ≤ 1
  second : ‖direction (B z - P z)‖ ≤ 1

theorem Bounds.unit {z : ℝ} (b : Bounds z) {i : Fin 23} {v : ℂ} (hv : Encloses z i v) :
    ‖v‖ ≤ 1 := by
  unfold Encloses at hv
  split_ifs at hv
  · simp [hv]
  · exact (b.first v hv).1
  · rw [hv]; exact b.post
  · rw [hv]; exact b.second
  · exact (b.last v hv).1

private theorem from_center {x y a : ℂ} (hx : ‖x-a‖ ≤ 1/2) (hy : ‖y-a‖ ≤ 1/2) :
    ‖x-y‖ ≤ 1 := by
  rw [show x-y = (x-a)-(y-a) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [hx,hy])

theorem Bounds.diameter {z : ℝ} (b : Bounds z) {i : Fin 23} {v w : ℂ}
    (hv : Encloses z i v) (hw : Encloses z i w) : ‖w-v‖ ≤ 1 := by
  unfold Encloses at hv hw
  split_ifs at hv hw
  · simp [hv,hw]
  · exact from_center (b.first _ hw).2 (b.first _ hv).2
  · simp [hv,hw]
  · simp [hv,hw]
  · exact from_center (b.last _ hw).2 (b.last _ hv).2

theorem Bounds.chord {z : ℝ} (b : Bounds z) {i j : Fin 23} {v w : ℂ}
    (h : Compatible i j) (hv : Encloses z i v) (hw : Encloses z j w) : ‖w-v‖ ≤ 1 := by
  obtain ⟨hij,h⟩ := h
  rcases h with h | h | rfl | h | h
  · have e : v = 0 := by simpa [Encloses,h] using hv
    simpa [e] using b.unit hw
  · have e : w = 0 := by simpa [Encloses,h] using hw
    simpa [e] using b.unit hv
  · exact b.diameter hv hw
  · have aux {k : Fin 23} {x : ℂ} (hk : 1 ≤ k.val) (hl : k.val ≤ 6) (hx : Encloses z k x) :
        firstWindow z x := by
      unfold Encloses at hx
      split_ifs at hx <;> first | exact hx | omega
    exact from_center (b.first _ (aux (h.1.trans hij) h.2 hw)).2
      (b.first _ (aux h.1 (hij.trans h.2) hv)).2
  · have aux {k : Fin 23} {x : ℂ} (hk : 15 ≤ k.val) (hl : k.val ≤ 21) (hx : Encloses z k x) :
        lastWindow z x := by
      unfold Encloses at hx
      split_ifs at hx <;> first | exact hx | omega
    exact from_center (b.last _ (aux (h.1.trans hij) h.2 hw)).2
      (b.last _ (aux h.1 (hij.trans h.2) hv)).2

end
end Bellman.RightPilot.Arc25.Gap
