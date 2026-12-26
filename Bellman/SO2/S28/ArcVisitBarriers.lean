import Bellman.SO2.S28.ContactGeometry
import Bellman.SO2.S28.ScalarCertificate

/-! A competitor below the B/C lower bound must obey all six A-class
arc barriers. The statement is for each actual support contact and does
not require consistency of the tie-breaking across different angles. -/

namespace Bellman.SO2

theorem EndRemoval.map {α β : Type*} {xs ys : List α} (h : EndRemoval xs ys)
    (f : α → β) : EndRemoval (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | front a _ ih => exact .front (f a) ih
  | back a _ ih =>
    simpa only [List.map_append,List.map_cons,List.map_nil] using EndRemoval.back (f a) ih

theorem CyclicEndRemoval.map {α β : Type*} {xs ys : List α} (h : CyclicEndRemoval xs ys)
    (f : α → β) : CyclicEndRemoval (xs.map f) (ys.map f) := by
  obtain ⟨l,r,a,rest,rfl,rfl,h⟩ := h
  exact ⟨l.map f,r.map f,f a,rest.map f,by simp,rfl,by simpa using h.map f⟩

namespace S28

open S29 (Mark)
open S29.Mark
open Set

private theorem drop_inserted_cyclic {slot : Slot} {order : List (Option Mark)}
    (h : CyclicEndRemoval slot.cycle order) :
    CyclicEndRemoval S29.cycle (order.filterMap id) := by
  have hT : some T ∈ order := h.perm.mem_iff.mpr (by cases slot <;> simp [Slot.cycle])
  have he : some T ∈ order.filter Option.isSome := List.mem_filter.mpr ⟨hT,rfl⟩
  have hn : order.filter Option.isSome ≠ [] := fun h => by simp [h] at he
  have hh := (h.restrict Option.isSome hn).map (fun o => o.getD F)
  have eq (l : List (Option Mark)) : (l.filter Option.isSome).map (fun o => o.getD F) =
      l.filterMap id := by
    induction l with
    | nil => rfl
    | cons o l ih => cases o <;> simp [ih]
  rw [eq,eq] at hh
  have hsc : slot.cycle.filterMap id = S29.cycle := by cases slot <;> rfl
  rwa [hsc] at hh

private theorem mark_time_pairwise {xs : List ℂ} {order : List (Option Mark)}
    {P : Option Mark → ℂ}
    (h : order.Pairwise (fun i j => xs.idxOf (P i) ≤ xs.idxOf (P j))) :
    (order.filterMap id).Pairwise (fun i j => xs.idxOf (P (some i)) ≤ xs.idxOf (P (some j))) := by
  apply h.filterMap id
  intro a b hle a' ha b' hb
  change a = some a' at ha
  change b = some b' at hb
  simpa only [ha,hb] using hle

private theorem mark_time_len {α : Type*} {xs : List ℂ} {order : List α}
    {pt : α → ℂ} (hpt : ∀ m, pt m ∈ xs)
    (h : order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j))) :
    chainLength (order.map pt) ≤ chainLength xs := by
  let time (m : α) : Fin xs.length := ⟨xs.idxOf (pt m),List.idxOf_lt_length (hpt m)⟩
  have he (m : α) : xs.get (time m) = pt m := List.getElem_idxOf (List.idxOf_lt_length (hpt m))
  simpa only [he] using chainLength_map_le_of_ordered xs time order h

private theorem time_le_of_mark_idx_lt {α : Type*} [BEq α] [LawfulBEq α] {order : List α}
    (time : α → ℕ) (h : order.Pairwise (fun i j => time i ≤ time j)) {i j : α}
    (hj : j ∈ order) (hij : order.idxOf i < order.idxOf j) : time i ≤ time j := by
  have hj' := List.idxOf_lt_length hj
  have hi' := hij.trans hj'
  have hh := (List.pairwise_iff_getElem.mp h) _ _ hi' hj' hij
  have eq (a : α) (h : order.idxOf a < order.length) : order[order.idxOf a] = a :=
    beq_iff_eq.mp (List.findIdx_getElem (p := (· == a)) (w := h))
  rwa [eq i hi',eq j hj'] at hh

def Slot.barrier (slot : Slot) (f m x : ℕ) : Prop :=
  match slot with
  | .initialX | .firstHyp => x ≤ f
  | .initialE => x ≤ m
  | .terminalX | .terminalE | .thirdHyp => m ≤ x

/-- The old atoms of a short traversal are on the two sides of the
anchor window prescribed by the A-orders. -/
theorem actual_base_barriers (z : Icc e27 S29.e28) {xs : List ℂ} {A : Anchors xs}
    {pt : Mark → ℂ} (hpt : ContactAssignment A z pt)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {m : ℝ} (hm : 0 ≤ m)
    (h₁ : m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} (cis A.angle))
    (h₂ : m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} (-cis A.angle))
    (hshort : chainLength xs < (candidateMass z+1/1000)*m) :
    xs.idxOf (pt r) ≤ A.first.val ∧ xs.idxOf (pt s) ≤ A.first.val ∧
      A.middle.val ≤ xs.idxOf (pt p) ∧ A.middle.val ≤ xs.idxOf (pt q) := by
  let time (m : Mark) := xs.idxOf (pt m)
  have hz := e27_e28_subset_parameterBand z.2
  obtain ⟨order, hcy, hFM, hMT, ht, hl⟩ := base_contacts_chronological hz hpt hn he hmin
  have hmem (m : Mark) : m ∈ order := hcy.perm.mem_iff.mpr (by cases m <;> decide)
  have hF : time F = A.first.val := by
    dsimp [time]
    rw [hpt.1,List.get_eq_getElem,List.idxOf_getElem hn]
  have hM : time M = A.middle.val := by
    dsimp [time]
    rw [hpt.2.1,List.get_eq_getElem,List.idxOf_getElem hn]
  have ha : order ∈ aOrders := by
    have h := anchor_order_classes hcy hFM hMT
    rw [List.append_assoc] at h
    rcases List.mem_append.mp h with h | h
    · exact h
    · have hb := bc_chain_lower z (norm_cis _) hpt.contacts hcy.perm h hm h₁ h₂
      exact (not_lt_of_ge (hb.trans hl) hshort).elim
  have hidx : order.idxOf r < order.idxOf F ∧ order.idxOf s < order.idxOf F ∧
      order.idxOf M < order.idxOf p ∧ order.idxOf M < order.idxOf q := by
    have hc : aOrders.all (fun o => decide
        (o.idxOf r < o.idxOf F ∧ o.idxOf s < o.idxOf F ∧
          o.idxOf M < o.idxOf p ∧ o.idxOf M < o.idxOf q)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hc _ ha)
  change time r ≤ _ ∧ time s ≤ _ ∧ _ ≤ time p ∧ _ ≤ time q
  rw [← hF, ← hM]
  exact ⟨time_le_of_mark_idx_lt time ht (hmem F) hidx.1,
    time_le_of_mark_idx_lt time ht (hmem F) hidx.2.1,
    time_le_of_mark_idx_lt time ht (hmem p) hidx.2.2.1,
    time_le_of_mark_idx_lt time ht (hmem q) hidx.2.2.2⟩

/-- Below the B/C lower bound, every possible support vertex at an interior
arc direction satisfies its prescribed weak time inequality. -/
theorem actual_arc_barrier (z : Icc e27 S29.e28) {xs : List ℂ} {A : Anchors xs}
    {pt : Mark → ℂ} (hpt : ContactAssignment A z pt)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {m : ℝ} (hm : 0 ≤ m)
    (h₁ : m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} (cis A.angle))
    (h₂ : m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} (-cis A.angle))
    (hshort : chainLength xs < (candidateMass z+1/1000)*m)
    (slot : Slot) {α : ℝ} (hα : α ∈ Ioo (-Real.arcsin (legB z)) 0)
    {x : ℂ} (hx : x ∈ xs)
    (hxmax : SupportsOn {y | y ∈ xs} (cis (A.angle+slot.angle (Real.arcsin (legB z)) α)) x) :
    slot.barrier A.first.val A.middle.val (xs.idxOf x) := by
  have hz := e27_e28_subset_parameterBand z.2
  obtain ⟨order,hcy,ht,_⟩ := inserted_contact_chronological hz hα hpt hn he hmin slot hx hxmax
  let base := order.filterMap id
  have hbase := drop_inserted_cyclic hcy
  have hs : base.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) :=
    mark_time_pairwise ht
  have hF : F ∈ base := hbase.perm.mem_iff.mpr (by decide : F ∈ S29.cycle)
  have hM : M ∈ base := hbase.perm.mem_iff.mpr (by decide : M ∈ S29.cycle)
  have hT : T ∈ base := hbase.perm.mem_iff.mpr (by decide : T ∈ S29.cycle)
  have hfm : xs.idxOf (pt F) < xs.idxOf (pt M) := by
    rw [hpt.1,hpt.2.1]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.first_lt_middle
  have hmt : xs.idxOf (pt M) < xs.idxOf (pt T) := by
    rw [hpt.2.1,hpt.2.2.1]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.middle_lt_last
  have ha : base ∈ aOrders := by
    have h := anchor_order_classes hbase
      (idxOf_lt_of_mark_time_lt hs hF hM hfm) (idxOf_lt_of_mark_time_lt hs hM hT hmt)
    rw [List.append_assoc] at h
    rcases List.mem_append.mp h with h | h
    · exact h
    · have hl := mark_time_len (fun m => (hpt.2.2.2 m).1) hs
      have hb := bc_chain_lower z (norm_cis _) hpt.contacts hbase.perm h hm h₁ h₂
      exact (not_lt_of_ge (hb.trans hl) hshort).elim
  have hslot := inserted_time hcy ha
  let P : Option Mark → ℂ := fun o => o.elim x pt
  let time (o : Option Mark) : ℕ := xs.idxOf (P o)
  have hNone : none ∈ order := hcy.perm.mem_iff.mpr (by cases slot <;> simp [Slot.cycle])
  have hF' : some F ∈ order := hcy.perm.mem_iff.mpr (by cases slot <;> simp [Slot.cycle])
  have hM' : some M ∈ order := hcy.perm.mem_iff.mpr (by cases slot <;> simp [Slot.cycle])
  have hFirst : time (some F) = A.first.val := by
    dsimp only [time,P,Option.elim]
    rw [hpt.1,List.get_eq_getElem,List.idxOf_getElem hn]
  have hMiddle : time (some M) = A.middle.val := by
    dsimp only [time,P,Option.elim]
    rw [hpt.2.1,List.get_eq_getElem,List.idxOf_getElem hn]
  cases slot <;> simp only [Slot.barrier,Slot.timeCondition] at hslot ⊢
  · have hh := time_le_of_mark_idx_lt time ht hF' hslot
    rwa [hFirst] at hh
  · have hh := time_le_of_mark_idx_lt time ht hM' hslot
    rwa [hMiddle] at hh
  · have hh := time_le_of_mark_idx_lt time ht hF' hslot
    rwa [hFirst] at hh
  all_goals
    have hh := time_le_of_mark_idx_lt time ht hNone hslot
    rwa [hMiddle] at hh

end S28
end Bellman.SO2
