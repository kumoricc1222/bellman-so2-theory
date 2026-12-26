import Bellman.SO2.ComplexInterval
import Init.Data.List.Sort.Lemmas

/-! Integer disc check for boxed planar zonotopes. It accounts for every
fractional combination of the actual vectors inside the input boxes. -/

namespace Bellman.SO2
namespace ZonotopeCheck

open Set
open GridInterval (scale grid_positive)

def pointSum : List GridPoint → GridPoint
  | [] => 0
  | p :: ps => p+pointSum ps

private theorem pointSum_val (ps : List GridPoint) :
    (pointSum ps).val = (ps.map GridPoint.val).sum := by
  induction ps with
  | nil => simp [pointSum]
  | cons p ps ih => simp [pointSum,ih]

private def insertSorted {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def sortList {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (sortList le xs)

private theorem insertSorted_perm {α : Type*} (le : α → α → Bool) (x : α) (xs : List α) :
    (insertSorted le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .rfl
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact .rfl
    · exact (ih.cons y).trans (.swap x y ys)

private theorem sortList_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (sortList le xs).Perm xs := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih => exact (insertSorted_perm le x _).trans (ih.cons x)

private theorem map_sortList {α β : Type*} (f : α → β) (le : β → β → Bool) (xs : List α) :
    (sortList (fun x y => le (f x) (f y)) xs).map f = sortList le (xs.map f) := by
  have hinsert (x : α) (ys : List α) :
      (insertSorted (fun a b => le (f a) (f b)) x ys).map f =
        insertSorted le (f x) (ys.map f) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertSorted,List.map_cons]
      split <;> simp [*, List.map_cons]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortList,List.map_cons,hinsert,ih]

def slopeOrder (a b : GridPoint) : Bool := decide (0 ≤ a.cross b)

def scan (r : ℤ) (p : GridPoint) : List GridPoint → Bool
  | [] => decide (p.normSq ≤ r^2)
  | q :: qs => decide (p.normSq ≤ r^2) && scan r (p+q) qs

private theorem scan_prefix {r : ℤ} (hr : 0 ≤ r) {p : GridPoint} {xs : List GridPoint}
    (h : scan r p xs = true) (k : ℕ) :
    ‖p.val+((xs.take k).map GridPoint.val).sum‖ ≤ (r : ℝ)/scale := by
  induction xs generalizing p k with
  | nil =>
    simpa only [List.take_nil,List.map_nil,List.sum_nil,add_zero] using
      GridPoint.norm_le hr (of_decide_eq_true h : p.normSq ≤ r^2)
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      simpa only [List.take_zero,List.map_nil,List.sum_nil,add_zero] using
        GridPoint.norm_le hr (of_decide_eq_true h₁ : p.normSq ≤ r^2)
    | succ k =>
      simpa only [List.take_succ_cons,List.map_cons,List.sum_cons,GridPoint.val_add,add_assoc]
        using ih h₂ k

def check (base : ComplexInterval) (gs : List ComplexInterval) (total : ℤ) : Bool :=
  let centers := gs.map ComplexInterval.center
  let B := base.center+pointSum (centers.map GridPoint.shift)
  let sorted := sortList slopeOrder (centers.map GridPoint.turn)
  let budget := total - (base.radius + (gs.map ComplexInterval.radius).sum)
  base.radiusValid && gs.all ComplexInterval.radiusValid && decide (0 ≤ budget) &&
    decide (sorted.Pairwise (fun p q => 0 ≤ p.cross q)) &&
    scan budget B sorted && scan budget B sorted.reverse

private theorem shift_turn (x : GridPoint) (t : ℝ) :
    t • x.val = x.shift.val + (if x.top then 1-t else t) • x.turn.val := by
  unfold GridPoint.turn GridPoint.shift
  split
  · simp [Complex.real_smul,Complex.ofReal_sub]
    ring
  · simp

private theorem center_split (data : List (ComplexInterval × ℂ × ℝ)) :
    (data.map (fun g => g.2.2 • g.1.center.val)).sum =
      ((data.map (fun g => g.1.center.shift.val)).sum) +
      ((data.map (fun g => (if g.1.center.top then 1-g.2.2 else g.2.2) • g.1.center.turn.val)).sum) := by
  induction data with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [shift_turn g.1.center g.2.2]
    abel

private theorem center_approx (data : List (ComplexInterval × ℂ × ℝ))
    (h : ∀ g ∈ data, g.1.Contains g.2.1 ∧ g.2.2 ∈ Icc (0:ℝ) 1 ∧ g.1.radiusValid = true) :
    ‖(data.map (fun g => g.2.2 • g.2.1)).sum -
      (data.map (fun g => g.2.2 • g.1.center.val)).sum‖ ≤
        ((data.map (fun g => g.1.radius)).sum : ℤ) / (scale : ℝ) := by
  induction data with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hxy,ht,hc⟩ := h g List.mem_cons_self
    have htail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    rw [show g.2.2 • g.2.1 + (gs.map (fun g => g.2.2 • g.2.1)).sum -
      (g.2.2 • g.1.center.val + (gs.map (fun g => g.2.2 • g.1.center.val)).sum) =
      (g.2.2 • (g.2.1-g.1.center.val)) + ((gs.map (fun g => g.2.2 • g.2.1)).sum -
      (gs.map (fun g => g.2.2 • g.1.center.val)).sum) by rw [smul_sub]; abel]
    apply (norm_add_le _ _).trans
    apply add_le_add _ htail
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (ComplexInterval.center_radius hxy hc)

theorem sound {base : ComplexInterval} {b : ℂ} {total : ℤ}
    (hb : base.Contains b) (data : List (ComplexInterval × ℂ × ℝ))
    (hdata : ∀ g ∈ data, g.1.Contains g.2.1 ∧ g.2.2 ∈ Icc (0:ℝ) 1)
    (hc : check base (data.map Prod.fst) total = true) :
    ‖b + (data.map (fun g => g.2.2 • g.2.1)).sum‖ ≤ (total : ℝ)/scale := by
  let centers := (data.map Prod.fst).map ComplexInterval.center
  let B := base.center+pointSum (centers.map GridPoint.shift)
  let pairs := data.map (fun g => (g.1.center.turn, if g.1.center.top then 1-g.2.2 else g.2.2))
  let order (a b : GridPoint × ℝ) := slopeOrder a.1 b.1
  let sorted := sortList order pairs
  let R : ℤ := total - (base.radius + ((data.map Prod.fst).map ComplexInterval.radius).sum)
  have hs : sorted.map Prod.fst = sortList slopeOrder (centers.map GridPoint.turn) := by
    unfold sorted
    rw [show order = (fun (a b : GridPoint × ℝ) => slopeOrder a.1 b.1) from rfl, map_sortList]
    simp [pairs,centers,Function.comp_def]
  change (base.radiusValid && (data.map Prod.fst).all ComplexInterval.radiusValid &&
    decide (0 ≤ R) && decide ((sortList slopeOrder (centers.map GridPoint.turn)).Pairwise
      (fun p q => 0 ≤ p.cross q)) &&
    scan R B (sortList slopeOrder (centers.map GridPoint.turn)) &&
    scan R B (sortList slopeOrder (centers.map GridPoint.turn)).reverse) = true at hc
  simp only [Bool.and_eq_true_iff] at hc
  have hbase := hc.1.1.1.1.1
  have hboxes := hc.1.1.1.1.2
  have hR : 0 ≤ R := of_decide_eq_true hc.1.1.1.2
  have horder := of_decide_eq_true hc.1.1.2
  have hperm := sortList_perm order pairs
  let realPairs := sorted.map (fun g => (g.1.val,g.2))
  have hreal : realPairs.map Prod.fst = (sorted.map Prod.fst).map GridPoint.val := by
    simp [realPairs,List.map_map,Function.comp_def]
  have hrp (x : ℂ × ℝ) (hx : x ∈ realPairs) :
      x.2 ∈ Icc (0 : ℝ) 1 ∧ UpperGenerator x.1 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hu' : u ∈ pairs := hperm.mem_iff.mp hu
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu'
    have ht := (hdata g hg).2
    refine ⟨?_,GridPoint.turn_upper _⟩
    change (if g.1.center.top then 1-g.2.2 else g.2.2) ∈ Icc (0:ℝ) 1
    split
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    · exact ht
  have hpair : realPairs.Pairwise (fun a b => 0 ≤ cross a.1 b.1) := by
    unfold realPairs
    rw [List.pairwise_map]
    change sorted.Pairwise (fun a b => 0 ≤ cross a.1.val b.1.val)
    have hh : (sorted.map Prod.fst).Pairwise (fun a b : GridPoint => 0 ≤ cross a.val b.val) := by
      rw [hs]
      exact horder.imp GridPoint.cross_nonneg
    exact List.pairwise_map.mp hh
  have hF (k : ℕ) : ‖B.val+((realPairs.take k).map Prod.fst).sum‖ ≤ (R : ℝ)/scale := by
    rw [List.map_take,hreal,hs,← List.map_take]
    exact scan_prefix hR hc.1.2 k
  have hBack (k : ℕ) :
      ‖B.val+((realPairs.reverse.take k).map Prod.fst).sum‖ ≤ (R : ℝ)/scale := by
    rw [List.map_take,List.map_reverse,hreal,hs,← List.map_reverse,← List.map_take]
    exact scan_prefix hR hc.2 k
  have hCenter := norm_le_of_zonotope_scans B.val realPairs
    (fun x hx => (hrp x hx).1) (fun x hx => (hrp x hx).2) hpair hF hBack
  have hsum : (realPairs.map (fun g => g.2 • g.1)).sum =
      (data.map (fun g => (if g.1.center.top then 1-g.2.2 else g.2.2) • g.1.center.turn.val)).sum := by
    unfold realPairs
    rw [List.map_map]
    change (sorted.map (fun g => g.2 • g.1.val)).sum = _
    calc
      _ = (pairs.map (fun g => g.2 • g.1.val)).sum :=
        ((show sorted.Perm pairs from hperm).map (fun g => g.2 • g.1.val)).sum_eq
      _ = _ := by
        unfold pairs
        rw [List.map_map]
        rfl
  have hB : B.val = base.center.val+(data.map (fun g => g.1.center.shift.val)).sum := by
    simp [B,centers,pointSum_val,List.map_map,Function.comp_def]
  rw [hsum,hB,add_assoc,← center_split] at hCenter
  have hError := center_approx data (fun g hg =>
    ⟨(hdata g hg).1,(hdata g hg).2,List.all_eq_true.mp hboxes _ (List.mem_map.mpr ⟨g,hg,rfl⟩)⟩)
  have hx : ‖b+(data.map (fun g => g.2.2 • g.2.1)).sum -
      (base.center.val+(data.map (fun g => g.2.2 • g.1.center.val)).sum)‖ ≤
      (base.radius : ℝ)/scale+((data.map (fun g => g.1.radius)).sum : ℤ)/(scale : ℝ) := by
    rw [show b+(data.map (fun g => g.2.2 • g.2.1)).sum -
      (base.center.val+(data.map (fun g => g.2.2 • g.1.center.val)).sum) =
      b-base.center.val+((data.map (fun g => g.2.2 • g.2.1)).sum -
        (data.map (fun g => g.2.2 • g.1.center.val)).sum) by abel]
    exact (norm_add_le _ _).trans (add_le_add (ComplexInterval.center_radius hb hbase) hError)
  let val := b+(data.map (fun g => g.2.2 • g.2.1)).sum
  let center := base.center.val+(data.map (fun g => g.2.2 • g.1.center.val)).sum
  change ‖val‖ ≤ _
  calc
    _ ≤ ‖base.center.val+(data.map (fun g => g.2.2 • g.1.center.val)).sum‖ +
        ‖b+(data.map (fun g => g.2.2 • g.2.1)).sum -
          (base.center.val+(data.map (fun g => g.2.2 • g.1.center.val)).sum)‖ := by
      change ‖val‖ ≤ ‖center‖ + ‖val-center‖
      have h := norm_add_le center (val-center)
      rwa [show center+(val-center)=val by abel] at h

    _ ≤ _ := (add_le_add hCenter hx).trans (by
      unfold R
      push_cast
      simp only [List.map_map,Function.comp_def,sub_div,add_div]
      linarith)

end ZonotopeCheck
end Bellman.SO2

namespace Bellman.SO2.ZonotopeCheck

open Set

theorem sound_of_forall₂ {base : ComplexInterval} {b : ℂ} {total : ℤ}
    {boxes : List ComplexInterval} {values : List (ℂ × ℝ)}
    (hb : base.Contains b)
    (h : List.Forall₂ (fun box val => box.Contains val.1 ∧ val.2 ∈ Icc (0:ℝ) 1) boxes values)
    (hc : check base boxes total = true) :
    ‖b+(values.map (fun g => g.2 • g.1)).sum‖ ≤ (total : ℝ)/GridInterval.scale := by
  have lift {bs : List ComplexInterval} {vs : List (ℂ × ℝ)}
      (h : List.Forall₂ (fun box val => box.Contains val.1 ∧ val.2 ∈ Icc (0:ℝ) 1) bs vs) :
      ∃ ds : List (ComplexInterval × ℂ × ℝ), ds.map Prod.fst = bs ∧ ds.map Prod.snd = vs ∧
        ∀ g ∈ ds, g.1.Contains g.2.1 ∧ g.2.2 ∈ Icc (0:ℝ) 1 := by
    induction h with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | @cons b v bs vs hv _ ih =>
      obtain ⟨d,hd₁,hd₂,hd⟩ := ih
      refine ⟨(b,v)::d,by simp [hd₁],by simp [hd₂],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hd x hx
  obtain ⟨ds,hds,hvs,hd⟩ := lift h
  rw [← hds] at hc
  rw [← hvs,List.map_map]
  exact sound hb ds hd hc

end Bellman.SO2.ZonotopeCheck
