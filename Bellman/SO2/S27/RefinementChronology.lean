import Bellman.SO2.S27.RefinementAutomaton
import Bellman.SO2.S27.OrderTrace

namespace Bellman.SO2.S27.OrderCover

abbrev fullRef := refinementConfig false #[]
abbrev lateRef := refinementConfig true #[]

private structure StepSpec (c : Config) (u i v : Nat) : Prop where
  decreases : v ≤ u
  atF : i = 24 → u = 25 ∧ v = 24
  atM : i = 12 → u = 24 ∧ v = 23
  early : i = 14 ∨ i = 15 ∨ i = 20 → 25 ≤ u
  terminal : i = 3 ∨ i = 8 → u < 24
  late : (i ≠ 13 ∨ u < 25) → c.next u i = some v
  difference : c.next u i ≠ some v → 25 ≤ v

private def edgeOK (u i : Nat) : Bool :=
  match fullRef.next u i with
  | none => true
  | some v =>
    decide (v ≤ u ∧ (i ≠ 24 ∨ (u = 25 ∧ v = 24)) ∧
      (i ≠ 12 ∨ (u = 24 ∧ v = 23)) ∧
      (!(i == 14 || i == 15 || i == 20) ∨ 25 ≤ u) ∧
      (!(i == 3 || i == 8) ∨ u < 24) ∧
      (lateRef.next u i = some v ∨ (i = 13 ∧ 25 ≤ u ∧ 25 ≤ v)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem table_ok : ∀ (u : Fin 54) (i : Fin 25), edgeOK u i = true := by decide +kernel

private theorem refinement_edge {u v : Nat} (i : Fin 25) (hu : u < 54)
    (h : fullRef.next u i = some v) : StepSpec lateRef u i v := by
  have hc := table_ok ⟨u,hu⟩ i
  simp only [edgeOK,h,decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at hc
  obtain ⟨hd,hf,hm,he,ht,hl⟩ := hc
  refine ⟨hd,fun hi => hf.resolve_left (not_not.mpr hi),fun hi => hm.resolve_left (not_not.mpr hi),?_,?_,?_,?_⟩
  · intro hi
    rcases he with hh | hh
    · rcases hi with hi | hi | hi <;> simp [hi] at hh
    · exact hh
  · intro hi
    rcases ht with hh | hh
    · rcases hi with hi | hi <;> simp [hi] at hh
    · exact hh
  · intro hi
    rcases hl with hh | ⟨hi',hu',_⟩
    · exact hh
    · rcases hi with hn | hn <;> omega
  · intro hn
    exact (hl.resolve_left hn).2.2

private structure Event where
  mark : Fin 25
  src : Nat
  dst : Nat

private def Ordered (a b : Event) := b.src ≤ a.dst

private theorem events_of_run (all late : Config)
    (edges : ∀ {u v : Nat} (i : Fin 25), u < 54 → all.next u i = some v → StepSpec late u i v)
    (ls : List (Fin 25)) {u v : Nat} (hu : u < 54)
    (run : consume all u (ls.map Fin.val) = some v) :
    ∃ es : List Event, es.map Event.mark = ls ∧ (∀ e ∈ es, StepSpec late e.src e.mark e.dst) ∧
      (∀ e ∈ es, e.src ≤ u) ∧ es.Pairwise Ordered ∧
      ((∀ e ∈ es, late.next e.src e.mark = some e.dst) →
        consume late u (ls.map Fin.val) = some v) := by
  induction ls generalizing u with
  | nil => exact ⟨[],rfl,by simp,by simp,.nil,fun _ => run⟩
  | cons i is ih =>
    cases hs : all.next u i with
    | none => simp only [List.map_cons,consume,hs,Option.none_bind] at run; contradiction
    | some w =>
      have edge := edges i hu hs
      have run' : consume all w (is.map Fin.val) = some v := by
        simpa only [List.map_cons,consume,hs,Option.some_bind] using run
      obtain ⟨es,marks,good,bound,pw,lspec⟩ := ih (lt_of_le_of_lt edge.decreases hu) run'
      let e : Event := ⟨i,u,w⟩
      refine ⟨e::es,by simp only [List.map_cons,marks,e],?_,?_,List.pairwise_cons.mpr ⟨bound,pw⟩,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact edge
        · exact good _ hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (bound x hx).trans edge.decreases
      · intro h
        have hl := h e List.mem_cons_self
        change late.next u i = some w at hl
        simp only [List.map_cons,consume,hl,Option.some_bind]
        exact lspec fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem comparable {α} {r : α → α → Prop} {xs : List α}
    (h : xs.Pairwise r) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) :
    a = b ∨ r a b ∨ r b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases hx : a = x
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · exact Or.inl hb.symm
      · exact Or.inr (Or.inl (head _ hb))
    · have ha' := (List.mem_cons.mp ha).resolve_left hx
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact Or.inr (Or.inr (head _ ha'))
      · exact ih tail ha' hb

private theorem chronology (all late : Config)
    (edges : ∀ {u v : Nat} (i : Fin 25), u < 54 → all.next u i = some v → StepSpec late u i v)
    (ls : List (Fin 25)) (t : Fin 25 → Nat) (hall : ∀ i, i ∈ ls)
    (ht : ls.Pairwise (fun i j => t i ≤ t j)) (run : consume all refinementStart (ls.map Fin.val) = some 0) :
    (t 15 ≤ t 24 ∧ t 20 ≤ t 24 ∧ t 12 ≤ t 3 ∧ t 12 ≤ t 8) ∧
      (consume late refinementStart (ls.map Fin.val) = some 0 ∨ (t 13 ≤ t 24 ∧ t 14 ≤ t 24)) := by
  classical
  obtain ⟨es,hmarks,hgood,_,hp,hlate⟩ := events_of_run all late edges ls (by decide : refinementStart < 54) run
  have time : es.Pairwise (fun a b => t a.mark ≤ t b.mark) := by
    have H := ht
    rw [← hmarks,List.pairwise_map] at H
    exact H
  have pairs := hp.and time
  have occurs (i : Fin 25) : ∃ e ∈ es, e.mark = i := List.mem_map.mp (hmarks ▸ hall i)
  have precedes {a b : Event} (ha : a ∈ es) (hb : b ∈ es) (h : b.dst < a.src) : t a.mark ≤ t b.mark := by
    rcases comparable pairs ha hb with rfl | h₁ | h₂
    · exact le_rfl
    · exact h₁.2
    · exact (not_le.mpr h h₂.1).elim
  obtain ⟨F,hF,mF⟩ := occurs 24
  obtain ⟨M,hM,mM⟩ := occurs 12
  have hf := (hgood F hF).atF (congrArg Fin.val mF)
  have hm := (hgood M hM).atM (congrArg Fin.val mM)
  have early (i : Fin 25) (hi : i.val = 14 ∨ i.val = 15 ∨ i.val = 20) : t i ≤ t 24 := by
    obtain ⟨e,he,me⟩ := occurs i
    have h := (hgood e he).early (by simpa only [me] using hi)
    simpa only [me,mF] using precedes he hF (by omega)
  have terminal (i : Fin 25) (hi : i.val = 3 ∨ i.val = 8) : t 12 ≤ t i := by
    obtain ⟨e,he,me⟩ := occurs i
    have h := (hgood e he).terminal (by simpa only [me] using hi)
    have hd := (hgood e he).decreases
    simpa only [mM,me] using precedes hM he (by omega)
  refine ⟨⟨early 15 (by decide),early 20 (by decide),terminal 3 (by decide),terminal 8 (by decide)⟩,?_⟩
  by_cases hl : ∀ e ∈ es, late.next e.src e.mark = some e.dst
  · exact Or.inl (hlate hl)
  push_neg at hl
  obtain ⟨e,he,hbad⟩ := hl
  have hg := hgood e he
  have ha : e.mark = 13 := Fin.ext (by
    by_contra hn
    exact hbad (hg.late (Or.inl hn)))
  have hd := hg.difference hbad
  have hs := hg.decreases
  exact Or.inr ⟨by simpa only [ha,mF] using precedes he hF (by omega),early 14 (by decide)⟩

theorem refinement_chronology (ls : List (Fin 25)) (t : Fin 25 → Nat)
    (hall : ∀ i, i ∈ ls) (ht : ls.Pairwise (fun i j => t i ≤ t j))
    (run : consume fullRef refinementStart (ls.map Fin.val) = some 0) :
    (t 15 ≤ t 24 ∧ t 20 ≤ t 24 ∧ t 12 ≤ t 3 ∧ t 12 ≤ t 8) ∧
      (consume lateRef refinementStart (ls.map Fin.val) = some 0 ∨ (t 13 ≤ t 24 ∧ t 14 ≤ t 24)) :=
  chronology fullRef lateRef refinement_edge ls t hall ht run

end Bellman.SO2.S27.OrderCover
