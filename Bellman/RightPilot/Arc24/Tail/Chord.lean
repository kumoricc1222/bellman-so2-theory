import Bellman.RightPilot.Arc24.Tail.Signs
import Bellman.RightPilot.Arc24.Tail.Bounds
import Bellman.RightPilot.Arc25.WideData

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25

/-- The same rank gaps as in Arc25. The middle profile is the unit
direction of B-Q. The two cuts may choose different angles. -/
def Encloses (z : ℝ) (i : Fin 23) (v : ℂ) : Prop :=
  if i.val = 0 ∨ i.val = 22 then v = 0
  else if i.val ≤ 8 then firstWindow z v
  else if i.val = 9 then v = afterQ z
  else if i.val ≤ 13 then v = Frame.V z (Joined.χ z) (Joined.r z)
  else lastWindow z v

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

theorem first_to_post {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h : z ≤ 1/4)
    (hs : 0 ≤ Joined.s z) (hr : Joined.r z ≤ 1/4) (hl : 0 ≤ lam z) (b : Bounds z)
    {v : ℂ} (hv : firstWindow z v) : ‖afterQ z - v‖ ≤ 1 := by
  obtain ⟨δ,hδ,hv⟩ := hv
  have hr0 : 0 ≤ Joined.r z := hs.trans (hδ.1.trans hδ.2)
  have ha : 17/20 ≤ legA z := by
    exact (Real.le_sqrt (by norm_num) (by linarith only [h])).2 (by linarith only [h])
  have hb : legB z ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h]⟩
  have ht : 0 ≤ t z := div_nonneg (legB_pos hz.1).le (legA_pos hz.2).le
  have ht' : t z ≤ 3/5 := (div_le_iff₀ (legA_pos hz.2)).2 (by linarith only [ha,hb])
  have hend (x : ℝ) (hx : x ∈ Icc (Joined.s z) (Joined.r z)) : ‖u x - u (Joined.r z)‖ ≤ Joined.r z :=
    (u_chord_le x (Joined.r z)).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith only [hx.1,hs])
  have hw : ‖v - u (Joined.r z)‖ ≤ 8/5 * Joined.r z := by
    rcases hv with rfl|rfl
    · have eq : xProfile (t z) (Joined.r z) (Joined.s z) δ - u (Joined.r z) =
          u (Joined.s z) - u (Joined.r z) + (t z:ℂ)*Complex.I*(u δ-u (Joined.r z)) := by
        unfold xProfile
        ring
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
        Complex.norm_I,mul_one]
      have e := mul_le_mul ht' (hend δ hδ) (norm_nonneg _) (by norm_num)
      linarith only [e,hend (Joined.s z) ⟨le_rfl,hδ.1.trans hδ.2⟩]
    · linarith only [hend δ hδ,hr0]
  have hj := Gap.jump_budget (legs_sq hz.1.le hz.2.le) ha (legB_pos hz.1).le hb hl hr0 hr b.post
  rw [norm_sub_rev]
  change ‖v - (u (Joined.r z) - (lam z:ℂ) * vq (legA z) (legB z))‖ ≤ 1
  convert (norm_add_le (v-u (Joined.r z)) ((lam z:ℂ)*vq (legA z) (legB z))).trans
    (by linarith only [hj,hw] :
      ‖v-u (Joined.r z)‖ + ‖(lam z:ℂ)*vq (legA z) (legB z)‖ ≤ 1) using 2
  abel

theorem wide_chord {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h : z ≤ 1/4)
    (hs : 0 ≤ Joined.s z) (hr : Joined.r z ≤ 1/4) (hl : 0 ≤ lam z) (b : Bounds z)
    {i j : Fin 23} (hij : i ≤ j) (hp : Gap.WidePair i j)
    {v w : ℂ} (hv : Encloses z i v) (hw : Encloses z j w) : ‖w-v‖ ≤ 1 := by
  have first {k : Fin 23} {x : ℂ} (hk : 1 ≤ k.val) (hu : k.val ≤ 8)
      (hx : Encloses z k x) : firstWindow z x := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have last {k : Fin 23} {x : ℂ} (hk : 14 ≤ k.val) (hu : k.val ≤ 21)
      (hx : Encloses z k x) : lastWindow z x := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have mid {k : Fin 23} {x : ℂ} (hk : 10 ≤ k.val) (hu : k.val ≤ 13)
      (hx : Encloses z k x) : x = Frame.V z (Joined.χ z) (Joined.r z) := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have same {c : ℂ} (ha : ‖v-c‖ ≤ 1/2) (hb : ‖w-c‖ ≤ 1/2) : ‖w-v‖ ≤ 1 := by
    rw [show w-v = (w-c)-(v-c) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [ha,hb])
  rcases hp with p|p|p|p|p|p
  · have e : v = 0 := by simpa [Encloses,p] using hv
    simpa [e] using b.unit hw
  · have e : w = 0 := by simpa [Encloses,p] using hw
    simpa [e] using b.unit hv
  · subst j
    exact b.diameter hv hw
  · by_cases e : i = j
    · subst j
      exact b.diameter hv hw
    have h1 := first p.1 (by omega) hv
    by_cases f : j.val ≤ 8
    · exact same (b.first _ h1).2 (b.first _ (first (by omega) f hw)).2
    have h2 : w = afterQ z := by
      unfold Encloses at hw
      split_ifs at hw <;> first | exact hw | omega
    rw [h2]
    exact first_to_post hz h hs hr hl b h1
  · rw [mid p.1 (by omega) hv,mid (by omega) p.2 hw,sub_self,norm_zero]
    norm_num
  · exact same (b.last _ (last p.1 (by omega) hv)).2 (b.last _ (last (by omega) p.2 hw)).2


/-- All allowed pairs on the closed part of the branch above the prefix event. -/
theorem chord {z : ℝ} (hz : z ∈ Joined.interval) (lo : Prefix.event ≤ z)
    {i j : Fin 23} (hij : i ≤ j) (hp : Gap.WidePair i j)
    {v w : ℂ} (hv : Encloses z i v) (hw : Encloses z j w) : ‖w-v‖ ≤ 1 := by
  have h : z ≤ 1/4 := hz.2.trans (by norm_num)
  have h01 : z ∈ Ioo (0:ℝ) 1 :=
    ⟨(Joined.ranges hz).1.1,by linarith only [h]⟩
  exact wide_chord h01 h (Joined.arc_order hz).1.le (OtherDisk.selected_short hz).2
    (signs hz).2.1 (bounds hz lo) hij hp hv hw

end Bellman.RightPilot.Arc24.Tail
