import Bellman.SO2.S27.MiddleOrderChecks.Part0
import Bellman.SO2.S27.MiddleOrderChecks.Part1
import Bellman.SO2.S27.MiddleOrderChecks.Part2
import Bellman.SO2.S27.MiddleOrderChecks.Part3
import Bellman.SO2.S27.MiddleOrderChecks.Part4
import Bellman.SO2.S27.MiddleOrderChecks.Part5
import Bellman.SO2.S27.MiddleOrderChecks.Part6
import Bellman.SO2.S27.MiddleOrderChecks.Part7
import Bellman.SO2.S27.MiddleOrderChecks.Part8
import Bellman.SO2.S27.MiddleOrderChecks.Part9
import Bellman.SO2.S27.RefinementLower

namespace Bellman.SO2.S27.MiddleOrderCover
open OrderCover FiniteGateFirstCell

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked :
    checkFast config (initial config start groups) states = true := by
  rw [checkFast_eq]
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  have he : states.toList = (states.toList.take 80) ++
      ((states.toList.drop 80).take 80) ++
      ((states.toList.drop 160).take 80) ++
      ((states.toList.drop 240).take 80) ++
      ((states.toList.drop 320).take 80) ++
      ((states.toList.drop 400).take 80) ++
      ((states.toList.drop 480).take 80) ++
      ((states.toList.drop 560).take 80) ++
      ((states.toList.drop 640).take 80) ++
      (states.toList.drop 720) := rfl
  conv_lhs => rw [he]
  simp only [List.all_append,checkedPart0,checkedPart1,checkedPart2,checkedPart3,checkedPart4,checkedPart5,checkedPart6,checkedPart7,checkedPart8,checkedPart9,Bool.and_self]

private theorem refinementBound (u : Fin 55) (i : Fin 25) : refineNext u i < 55 := by
  have h : ∀ (d : Fin 55) (a : Fin 25), refineNext d a < 55 := by decide +kernel
  exact h u i

private theorem consume_refinement_bound {u : ℕ} (hu : u < 55) (labels : List (Fin 25)) :
    ((consume (refinementConfig false #[]) u (labels.map Fin.val)).getD 54) < 55 := by
  induction labels generalizing u with
  | nil => exact hu
  | cons i is ih =>
    simp only [List.map_cons,consume]
    cases hr : (refinementConfig false #[]).next u i with
    | none => change 54 < 55; decide
    | some v =>
      have hv := refinementBound ⟨u,hu⟩ i
      have hv' : v < 55 := by simpa only [refineNext,hr,Option.getD_some] using hv
      exact ih hv'

private theorem consume_refinement_dead (labels : List ℕ) :
    (consume (refinementConfig false #[]) 54 labels).getD 54 = 54 := by
  cases labels with
  | nil => rfl
  | cons i is =>
      have h : (refinementConfig false #[]).next 54 i = none := by
        change ((#[] : Array (Option ℕ))[i]?).getD none = none
        simp
      simp only [consume,h,Option.none_bind,Option.getD_none]

private theorem encoding_div (d u : ℕ) (hu : u < 55) : combine d u / 55 = d := by
  unfold combine
  omega

private theorem encoding_mod (d u : ℕ) (hu : u < 55) : combine d u % 55 = u := by
  unfold combine
  omega

private theorem consume_parts (d u : ℕ) (hu : u < 55) (labels : List (Fin 25)) :
    consume config (combine d u) (labels.map Fin.val) =
      (consume LowOrderCover.config d (LowOrderCover.project labels)).map (fun a =>
        combine a ((consume (refinementConfig false #[]) u (labels.map Fin.val)).getD 54)) := by
  induction labels generalizing d u with
  | nil => rfl
  | cons i is ih =>
    have hi : (⟨i.val%25,Nat.mod_lt _ (by decide)⟩ : Fin 25) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have href : refineNext u i < 55 := refinementBound ⟨u,hu⟩ i
    have he :
        (consume (refinementConfig false #[]) (refineNext u i) (is.map Fin.val)).getD 54 =
        (consume (refinementConfig false #[]) u ((i::is).map Fin.val)).getD 54 := by
      simp only [refineNext,List.map_cons,consume]
      cases hr : (refinementConfig false #[]).next u i with
      | none => exact consume_refinement_dead _
      | some e => rfl
    simp only [List.map_cons,consume,config,next,encoding_div _ _ hu,encoding_mod _ _ hu,hi]
    by_cases h : i ∈ alphabet19
    · simp only [h,if_true,pure,bind,LowOrderCover.project,List.filter_cons,decide_true,
        List.map_cons,consume,LowOrderCover.config]
      cases h' : LowOrderCover.next d (LowOrderCover.encode i) with
      | none => rfl
      | some a =>
        change consume config (combine a (refineNext u i)) (is.map Fin.val) = _
        rw [ih _ _ href,he]
        rfl
    · simp only [h,if_false,pure,bind,LowOrderCover.project,List.filter_cons,decide_false]
      change consume config (combine d (refineNext u i)) (is.map Fin.val) = _
      rw [ih _ _ href,he]
      rfl

/-- Every anchored chronology either belongs to the ordered or
exceptional class, or has a single common gate covering every full cut. -/
theorem cover {order : List (Fin 25)} (hcy : CyclicEndRemoval (List.finRange 25) order)
    (hF : order.idxOf 24 < order.idxOf 12) (hM : order.idxOf 12 < order.idxOf 0) :
    (∃ d, consume LowOrderCover.config LowOrderCover.start (LowOrderCover.project order) = some d ∧
      d.testBit 0 = true) ∨
    (consume (refinementConfig false #[]) refinementStart (order.map Fin.val) = some 0) ∨
    (∃ g ∈ groups, ∀ j, 0 < j → j ≤ order.length →
      ∃ f k, (strip 25 f k).Perm ((order.drop j).map Fin.val) ∧ goodCut f k g = true) := by
  obtain ⟨_,_,_,u,_,_,hphase,hcons,_⟩ := LowOrderCover.run_of_chronology hcy hF hM
  by_cases ho : u.node.testBit 0 = true
  · exact Or.inl ⟨u.node,hcons,ho⟩
  apply Or.inr
  let s := (consume (refinementConfig false #[]) refinementStart (order.map Fin.val)).getD 54
  by_cases hx : s = 0
  · apply Or.inl
    cases hs : consume (refinementConfig false #[]) refinementStart (order.map Fin.val) with
    | none => simp [s,hs] at hx
    | some v => simpa [s,hs] using hx
  apply Or.inr
  have hs : s < 55 := consume_refinement_bound (by decide : refinementStart < 55) order
  have hrun : consume config start (order.map Fin.val) = some (combine u.node s) := by
    rw [start,consume_parts _ _ (by decide : refinementStart < 55),hcons]
    rfl
  have hcy' : CyclicEndRemoval (List.range 25) (order.map Fin.val) := by
    have he : (List.finRange 25).map Fin.val = List.range 25 := by decide +kernel
    exact he ▸ hcy.map Fin.val
  obtain ⟨f,hf,cuts,w,hw,hzero,hnode,hcuts⟩ := run_of_cyclic25 rfl start groups hcy' hrun
  have ha : config.accepts w.node = true := by
    rw [hnode]
    simp only [config,encoding_div _ _ hs,encoding_mod _ _ hs,hphase,decide_true,
      Bool.not_eq_true',Bool.true_and,Bool.and_eq_true]
    exact ⟨Bool.eq_false_iff.mpr ho, decide_eq_true hx⟩
  obtain ⟨g,hg,hgood⟩ := checkFast_sound checked hf hw hzero ha
  refine ⟨g,hg,fun j hj hj' => ?_⟩
  obtain ⟨t,ht,hp⟩ := hcuts j hj (by simpa using hj')
  exact ⟨t.first,t.remaining,by simpa only [List.map_drop] using hp,hgood t ht⟩

end Bellman.SO2.S27.MiddleOrderCover
