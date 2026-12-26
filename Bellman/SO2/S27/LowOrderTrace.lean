import Bellman.SO2.S27.LowOrderCover
import Bellman.SO2.S27.OrderTrace
import Bellman.SO2.S28.ArcVisitBarriers

namespace Bellman.SO2.S27.LowOrderCover
open OrderCover FiniteGateFirstCell

/-- Indices in the projected 19-mark boundary. -/
def encode (i : Fin 25) : ℕ := alphabet19.idxOf i

def project (order : List (Fin 25)) : List ℕ :=
  (order.filter (fun i => decide (i ∈ alphabet19))).map encode

private theorem projected_boundary : project (List.finRange 25) = List.range 19 := by
  decide +kernel

theorem mark19_encode {i : Fin 25} (hi : i ∈ alphabet19) : mark19 (encode i) = i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  unfold mark19 encode
  rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
  rfl

private theorem proj_nonempty {order : List (Fin 25)}
    (h : CyclicEndRemoval (List.finRange 25) order) :
    order.filter (fun i => decide (i ∈ alphabet19)) ≠ [] := by
  have h0 : (0 : Fin 25) ∈ order := h.perm.mem_iff.mpr (List.mem_finRange _)
  have hm : (0 : Fin 25) ∈ order.filter (fun i => decide (i ∈ alphabet19)) :=
    List.mem_filter.mpr ⟨h0,by decide⟩
  exact fun he => by simp [he] at hm

theorem project_cyclic {order : List (Fin 25)}
    (h : CyclicEndRemoval (List.finRange 25) order) :
    CyclicEndRemoval (List.range 19) (project order) := by
  rw [← projected_boundary]
  exact (h.restrict _ (proj_nonempty h)).map encode

private def anchor (label : Fin 25) : Option ℕ :=
  if label = 24 then some 0 else if label = 12 then some 1 else
    if label = 0 then some 2 else none

private def advance (phase : ℕ) : List ℕ → Option ℕ
  | [] => some phase
  | a::as => if phase = a then advance (phase+1) as else none

private theorem step_phase (node mark : ℕ) {p : ℕ}
    (h : (match anchor (mark19 mark) with
      | none => some (node/4)
      | some a => if node/4 = a then some (node/4+1) else none) = some p) :
    ∃ d, next node mark = some d ∧ d/4 = p := by
  let finish (stage : ℕ) :=
    let seenJ := node.testBit 1
    let label := mark19 mark
    let ordered := node.testBit 0 &&
      !(decide (label = 15 ∨ label = 20) && decide (0 < stage)) &&
      !(decide (label = 3 ∨ label = 8) && decide (stage < 2)) &&
      !(decide (label = 0 ∨ label = 3 ∨ label = 8) && !seenJ)
    4*stage + (if seenJ || decide (label = 9) then 2 else 0) + (if ordered then 1 else 0)
  refine ⟨finish p,?_,?_⟩
  · cases ha : anchor (mark19 mark) with
    | none =>
      have hp : node/4 = p := by simpa [ha] using h
      unfold anchor at ha
      simp [next,ha,finish,hp]
    | some k =>
      by_cases hk : node/4 = k
      · have hp : node/4+1 = p := by simpa [ha,hk] using h
        unfold anchor at ha
        have hpk : k+1 = p := by omega
        subst p
        simp [next,ha,hk,finish]
      · simp [ha,hk] at h
  · dsimp only [finish]
    split <;> split <;> omega

private theorem consume_phase (order : List ℕ) (node finalPhase : ℕ)
    (h : advance (node/4) (order.filterMap (anchor ∘ mark19)) = some finalPhase) :
    ∃ d, consume config node order = some d ∧ d/4 = finalPhase := by
  induction order generalizing node with
  | nil => exact ⟨node,rfl,Option.some.inj h⟩
  | cons a as ih =>
    cases ha : anchor (mark19 a) with
    | none =>
      have hstep : ∃ d, next node a = some d ∧ d/4 = node/4 := step_phase _ _ (by simp [ha])
      obtain ⟨d,hd,hp⟩ := hstep
      have h' : advance (d/4) (as.filterMap (anchor ∘ mark19)) = some finalPhase := by
        simpa [Function.comp_def,ha,hp] using h
      obtain ⟨e,he,hef⟩ := ih d h'
      exact ⟨e,by simpa [consume,config,hd] using he,hef⟩
    | some k =>
      have h' : (if node/4 = k then advance (node/4+1) (as.filterMap (anchor ∘ mark19))
        else none) = some finalPhase := by
        simpa [Function.comp_def,ha,advance] using h
      split at h'
      · rename_i hk
        obtain ⟨d,hd,hp⟩ := step_phase node a (p := node/4+1) (by simp [ha,hk])
        obtain ⟨e,he,hef⟩ := ih d (by simpa [hp] using h')
        exact ⟨e,by simpa [consume,config,hd] using he,hef⟩
      · contradiction

private theorem filterMap_anchor_project (order : List (Fin 25)) :
    (project order).filterMap (anchor ∘ mark19) = order.filterMap anchor := by
  induction order with
  | nil => rfl
  | cons a as ih =>
    unfold project at ih ⊢
    by_cases ha : a ∈ alphabet19
    · simp only [List.filter_cons,decide_eq_true ha,if_true,List.map_cons,List.filterMap_cons,
        Function.comp_apply,mark19_encode ha]
      rw [ih]
    · have hn : anchor a = none := by
        unfold anchor
        have ha₀ : a ≠ 0 := fun h => ha (h ▸ (by decide : (0:Fin 25) ∈ alphabet19))
        have ha₁ : a ≠ 12 := fun h => ha (h ▸ (by decide : (12:Fin 25) ∈ alphabet19))
        have ha₂ : a ≠ 24 := fun h => ha (h ▸ (by decide : (24:Fin 25) ∈ alphabet19))
        simp [ha₀,ha₁,ha₂]
      simpa [ha,hn] using ih

set_option maxRecDepth 40000 in
private theorem anchor_boundary : (List.finRange 25).filterMap anchor = [2,1,0] := by
  decide +kernel

private theorem anchor_value {a : Fin 25} {x : ℕ} (h : anchor a = some x) :
    (a = 24 ∧ x = 0) ∨ (a = 12 ∧ x = 1) ∨ (a = 0 ∧ x = 2) := by
  by_cases h24 : a = 24
  · simp [anchor,h24] at h
    exact Or.inl ⟨h24,h.symm⟩
  by_cases h12 : a = 12
  · simp [anchor,h24,h12] at h
    exact Or.inr (Or.inl ⟨h12,h.symm⟩)
  by_cases h0 : a = 0
  · simp [anchor,h24,h12,h0] at h
    exact Or.inr (Or.inr ⟨h0,h.symm⟩)
  · simp [anchor,h24,h12,h0] at h

private theorem anchor_ordered {order : List (Fin 25)}
    (h : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0) :
    order.filterMap anchor = [0,1,2] := by
  have hn := h.perm.nodup_iff.mpr (List.nodup_finRange _)
  have hp : List.Pairwise (fun i j => order.idxOf i < order.idxOf j) order := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.idxOf_getElem hn] using hij
  have hmono {a b : Fin 25} {x y : ℕ}
      (ha : anchor a = some x) (hb : anchor b = some y)
      (hab : order.idxOf a < order.idxOf b) : x ≤ y := by
    rcases anchor_value ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases anchor_value hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hs : (order.filterMap anchor).Pairwise (· ≤ ·) := by
    rw [List.pairwise_filterMap]
    exact hp.imp (fun hab _ ha _ hb => hmono (by simpa using ha) (by simpa using hb) hab)
  have hh := h.perm.filterMap anchor
  rw [anchor_boundary] at hh
  exact List.eq_of_perm_of_sorted (hh.trans (by decide)) hs (by decide)

/-- The actual chronological order realizes an accepted-phase run, with
all physical suffixes recovered before any mask is tested. -/
theorem run_of_chronology {order : List (Fin 25)}
    (h : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0) :
    ∃ s ∈ initial config start groups, ∃ (cuts : List State) (u : State),
      Run config s cuts u ∧ u.remaining = 0 ∧ u.node/4 = 3 ∧
      consume config start (project order) = some u.node ∧
      ∀ j, 0 < j → j ≤ (project order).length → ∃ t ∈ s::cuts,
        (strip 19 t.first t.remaining).Perm ((project order).drop j) := by
  have hp := anchor_ordered h h₁ h₂
  have ha : advance (start/4) ((project order).filterMap (anchor ∘ mark19)) = some 3 := by
    rw [filterMap_anchor_project,hp]
    rfl
  obtain ⟨d,hd,hphase⟩ := consume_phase (project order) start 3 ha
  obtain ⟨s,hs,cuts,u,hr,hu,he,hcuts⟩ := run_of_cyclic19 rfl start groups (project_cyclic h) hd
  exact ⟨s,hs,cuts,u,hr,hu,he ▸ hphase,he ▸ hd,hcuts⟩

end Bellman.SO2.S27.LowOrderCover
