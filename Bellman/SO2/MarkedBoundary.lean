import Bellman.SO2.SupportTilt
import Mathlib.Data.List.Sort

/-! Contact normals cut at a supporting edge induce contiguous blocks of
labels in boundary order, even if several labels choose the same vertex. -/

namespace Bellman.SO2

open Set

theorem exists_strict_direction_in_cut {S : Set ℂ} (hS : S.Finite)
    {x : ℂ} (hx : x ∈ (convexHull ℝ S).extremePoints ℝ)
    {cut : ℝ} (hcut : ¬ StrictSupportOn S (cis cut) x) :
    ∃ t ∈ Ioo cut (cut+2*Real.pi), StrictSupportOn S (cis t) x := by
  obtain ⟨t,_,ht⟩ := exists_strict_direction hS hx
  let hp : 0 < 2*Real.pi := mul_pos two_pos Real.pi_pos
  let θ := toIocMod hp cut t
  have hθ := toIocMod_mem_Ioc hp cut t
  have hdir : cis θ = cis t := by
    rw [← toIocMod_add_toIocDiv_zsmul hp cut t]
    exact (cis_periodic.zsmul (toIocDiv hp cut t) θ).symm
  have hs : StrictSupportOn S (cis θ) x := by
    rw [hdir]
    exact fun y hy hyx => ht y (subset_convexHull ℝ S hy) hyx
  refine ⟨θ,⟨hθ.1,lt_of_le_of_ne hθ.2 ?_⟩,hs⟩
  intro he
  exact hcut (by rwa [he, cis_periodic cut] at hs)

/-- Sort the full vertex list using representatives of the strict normal
intervals cut at the chosen supporting edge. -/
theorem sort_vertices_at_cut {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    {cut : ℝ} (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x) :
    ∃ (boundary : List ℂ) (angle : ℂ → ℝ),
      boundary.Perm xs ∧ OrientedBoundary boundary ∧
      boundary.Pairwise (fun x y => angle x < angle y) ∧
      ∀ x ∈ xs, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
        StrictSupportOn {x | x ∈ xs} (cis (angle x)) x := by
  classical
  let S : Set ℂ := {x | x ∈ xs}
  let K := convexHull ℝ S
  have hr (x : ℂ) (h : x ∈ xs) := exists_strict_direction_in_cut
    (List.finite_toSet xs) (he x h) (hcut x h)
  let angle (x : ℂ) : ℝ := if h : x ∈ xs then Classical.choose (hr x h) else 0
  have ha (x : ℂ) (hx : x ∈ xs) :
      angle x ∈ Ioo cut (cut+2*Real.pi) ∧ StrictSupportOn S (cis (angle x)) x := by
    simpa only [angle,dif_pos hx] using Classical.choose_spec (hr x hx)
  let leAngle (x y : ℂ) : Bool := decide (angle x ≤ angle y)
  let boundary := xs.mergeSort leAngle
  have hp : boundary.Perm xs := List.mergeSort_perm _ _
  have hb (x : ℂ) (hx : x ∈ boundary) := hp.mem_iff.mp hx
  have htrans (x y z : ℂ) (hxy : leAngle x y) (hyz : leAngle y z) : leAngle x z :=
    decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz))
  have htotal (x y : ℂ) : leAngle x y || leAngle y x := by
    rcases le_total (angle x) (angle y) with h | h <;> simp [leAngle,h]
  have hn' : boundary.Nodup := hn.perm hp.symm
  have hsorted : boundary.Pairwise (fun x y => angle x ≤ angle y) :=
    (List.sorted_mergeSort htrans htotal xs).imp (fun h => of_decide_eq_true h)
  have hstrict : boundary.Pairwise (fun x y => angle x < angle y) := by
    apply List.Pairwise.imp_of_mem _ (hsorted.and hn')
    intro x y hx hy h
    refine lt_of_le_of_ne h.1 (fun eq => ?_)
    have h₁ := (ha x (hb x hx)).2 y (hb y hy) h.2.symm
    have h₂ := (ha y (hb y hy)).2 x (hb x hx) h.2
    rw [← eq] at h₂
    exact h₁.asymm h₂
  refine ⟨boundary,angle,hp,?_,hstrict,ha⟩
  let tagged := boundary.map (fun x => (angle x,x))
  have htag : tagged.map Prod.snd = boundary := by simp [tagged,List.map_map,Function.comp_def]
  rw [← htag]
  apply OrientedBoundary.of_sorted_supports (K := K) (turn := cut)
  · exact List.pairwise_map.mpr hstrict
  · simp only [tagged,List.forall_mem_map]
    exact fun x hx => ⟨(ha x (hb x hx)).1.1,(ha x (hb x hx)).1.2.le⟩
  · rwa [htag]
  · simpa only [tagged,List.forall_mem_map] using (fun x hx => he x (hb x hx))
  · simp only [tagged,List.forall_mem_map]
    intro x hx y hy
    have hconv : Convex ℝ {y | dot (cis (angle x)) y ≤ dot (cis (angle x)) x} := by
      intro a ha b hb u v hu hv huv
      change dot (cis (angle x)) a ≤ _ at ha
      change dot (cis (angle x)) b ≤ _ at hb
      change dot (cis (angle x)) (u • a + v • b) ≤ _
      rw [dot_add,dot_smul,dot_smul]
      have h₁ := mul_le_mul_of_nonneg_left ha hu
      have h₂ := mul_le_mul_of_nonneg_left hb hv
      nlinarith only [h₁,h₂,congrArg (fun u => u*dot (cis (angle x)) x) huv]
    apply (convexHull_min _ hconv) hy
    intro w hw
    by_cases hwx : w = x
    · simp [hwx]
    · exact ((ha x (hb x hx)).2 w hw hwx).le

/-- A single boundary, chosen independently of the marks, partitions every
strictly exposing sorted list into vertex blocks. -/
theorem flatten_at_cut {α : Type*} {xs boundary : List ℂ} {marks : List α}
    (hn : xs.Nodup) {cut : ℝ}
    (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    {angle : ℂ → ℝ} (hp : boundary.Perm xs)
    (hangle : boundary.Pairwise (fun x y => angle x < angle y))
    (ha : ∀ x ∈ xs, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn {x | x ∈ xs} (cis (angle x)) x)
    (point : α → ℂ) (arg : α → ℝ)
    (hmark : ∀ i ∈ marks, point i ∈ xs ∧ arg i ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn {x | x ∈ xs} (cis (arg i)) (point i))
    (hsorted : marks.Pairwise (fun i j => arg i < arg j)) :
    boundary.flatMap (fun x => marks.filter (fun i => decide (point i = x))) = marks := by
  classical
  let block (x : ℂ) := marks.filter (fun i => decide (point i = x))
  have hb (x : ℂ) (hx : x ∈ boundary) := hp.mem_iff.mp hx
  have hblock (x : ℂ) (i : α) : i ∈ block x ↔ i ∈ marks ∧ point i = x := by simp [block]
  have hflat : (boundary.flatMap block).Pairwise (fun i j => arg i < arg j) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => hsorted.sublist List.filter_sublist, ?_⟩
    apply List.Pairwise.imp_of_mem _ (hangle.and (hn.perm hp.symm))
    intro x y hx hy hxy i hi j hj
    obtain ⟨him,he₁⟩ := (hblock x i).mp hi
    obtain ⟨hjm,he₂⟩ := (hblock y j).mp hj
    have hix := (hmark i him).2.2
    have hjy := (hmark j hjm).2.2
    rw [he₁] at hix
    rw [he₂] at hjy
    exact strict_support_angle_order (hb x hx) (hb y hy) hxy.2 (hcut x (hb x hx)) (hcut y (hb y hy))
      (ha x (hb x hx)).1 (hmark i him).2.1 (ha y (hb y hy)).1 (hmark j hjm).2.1
      (ha x (hb x hx)).2 hix (ha y (hb y hy)).2 hjy hxy.1
  have hpflat : (boundary.flatMap block).Perm marks := by
    apply (List.perm_ext_iff_of_nodup (hflat.imp (fun h eq => h.ne (congrArg arg eq)))
      (hsorted.imp (fun h eq => h.ne (congrArg arg eq)))).mpr
    intro i
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨x,_,hi⟩
      exact ((hblock x i).mp hi).1
    · intro hi
      exact ⟨point i,hp.mem_iff.mpr (hmark i hi).1,(hblock _ _).mpr ⟨hi,rfl⟩⟩
  have hEq : boundary.flatMap block = marks := by
    let R := fun i j : α => arg i < arg j ∨ i = j
    haveI : IsAntisymm α R := ⟨fun i j h₁ h₂ => by
      rcases h₁ with h | h
      · rcases h₂ with h' | h'
        · exact (h.asymm h').elim
        · exact h'.symm
      · exact h⟩
    exact List.eq_of_perm_of_sorted (r := R) hpflat (hflat.imp Or.inl) (hsorted.imp Or.inl)
  exact hEq

/-- Given strictly exposing representatives in the prescribed angular
order, the label list can be realized in actual chronological order.
Labels choosing the same vertex are grouped in one visit. -/
theorem cyclic_marked_traversal {α : Type*} {xs : List ℂ} {marks : List α}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut : ℝ} (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (point : α → ℂ) (arg : α → ℝ)
    (hmark : ∀ i ∈ marks, point i ∈ xs ∧ arg i ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn {x | x ∈ xs} (cis (arg i)) (point i))
    (hsorted : marks.Pairwise (fun i j => arg i < arg j)) (hne : marks ≠ []) :
    ∃ order : List α, CyclicEndRemoval marks order ∧
      ∃ bs : List (List α), order = bs.flatten ∧
        List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
          bs (xs.filter (fun x => decide (∃ i ∈ marks, point i = x))) := by
  classical
  let S : Set ℂ := {x | x ∈ xs}
  let block (x : ℂ) := marks.filter (fun i => decide (point i = x))
  let keep (x : ℂ) : Bool := decide (∃ i ∈ marks, point i = x)
  obtain ⟨boundary,angle,hp,hccw,hangle,ha⟩ := sort_vertices_at_cut hn he hcut
  have hblock (x : ℂ) (i : α) : i ∈ block x ↔ i ∈ marks ∧ point i = x := by simp [block]
  have hEq : boundary.flatMap block = marks :=
    flatten_at_cut hn hcut hp hangle ha point arg hmark hsorted
  obtain ⟨i,is,his⟩ := List.exists_cons_of_ne_nil hne
  have hi : i ∈ marks := by simp [his]
  have hv : point i ∈ xs := (hmark i hi).1
  have hneX : xs ≠ [] := by intro hx; simp [hx] at hv
  have hcy := cyclic_endRemoval_of_shortest (convex_convexHull ℝ S) hccw hp.symm hneX hn he hmin
  have hv' : point i ∈ xs.filter keep := List.mem_filter.mpr ⟨hv, decide_eq_true ⟨i,hi,rfl⟩⟩
  have hn' : xs.filter keep ≠ [] := fun hh => by simp [hh] at hv'
  obtain ⟨bs,hbs,ho⟩ := (hcy.restrict keep hn').expand_blocks block (by
    intro x hx
    obtain ⟨i,hi,heq⟩ : ∃ i ∈ marks, point i = x := by simpa [keep] using (List.mem_filter.mp hx).2
    intro hnil
    have := (hblock x i).mpr ⟨hi,heq⟩
    simp [hnil] at this)
  have hEq' (boundary : List ℂ) : (boundary.filter keep).flatMap block = boundary.flatMap block := by
    induction boundary with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : ∃ i ∈ marks, point i = x
      · simpa [keep,hx,List.flatMap_cons] using congrArg (block x ++ ·) ih
      · have hnil : block x = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro i hi
          exact hx ⟨i,(hblock x i).mp hi⟩
        simpa [keep,hx,hnil,List.flatMap_cons] using ih
  rw [hEq' boundary,hEq] at ho
  exact ⟨bs.flatten,ho,bs,rfl,hbs⟩

end Bellman.SO2
