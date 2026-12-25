import Bellman.Geometry.FaceSplit
import Bellman.Triangle.MarkProjection
import Bellman.SO2.MarkedChronology

open Set List Bellman.SO2 Bellman.General
open scoped Classical
namespace Bellman.Geometry

private theorem side_affine (a b c d : ℂ) (t : ℝ) :
    sideOfChord a b (c+t • (d-c)) = (1-t)*sideOfChord a b c+t*sideOfChord a b d := by
  unfold sideOfChord
  rw [show c+t • (d-c)-a = (1-t) • (c-a)+t • (d-a) by
    simp only [smul_sub,sub_smul,one_smul]; abel,dot_add,dot_smul,dot_smul]

private theorem weighted_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*a+t*b := by
  rcases ht.1.eq_or_lt with e|e
  · simpa [← e] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos e hb)

/-- The suffix half-plane excludes all contacts, including tangencies,
overlaps, and endpoints, between any two nonadjacent closed chords. -/
theorem disjoint_nonadjacent {K : Set ℂ} (hK : Convex ℝ K) (pre mid post : List ℂ)
    (a b c d : ℂ) (nd : (pre ++ a::b::(mid ++ c::d::post)).Nodup)
    (he : ∀ z ∈ pre ++ a::b::(mid ++ c::d::post), z ∈ K.extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm (pre ++ a::b::(mid ++ c::d::post)) →
      chainLength (pre ++ a::b::(mid ++ c::d::post)) ≤ chainLength ys) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  let tail := mid ++ c::d::post
  have n : (a::b::tail).Nodup := nd.sublist (sublist_append_right _ _)
  have na := (nodup_cons.mp n).1
  have nb := (nodup_cons.mp (nodup_cons.mp n).2).1
  have rest (z : ℂ) (hz : z ∈ tail) : z ∈ K.extremePoints ℝ ∧ z ≠ a ∧ z ≠ b := by
    refine ⟨he z (mem_append_right _ (mem_cons_of_mem _ (mem_cons_of_mem _ hz))),
      fun eq => na (mem_cons_of_mem _ (eq ▸ hz)),fun eq => nb (eq ▸ hz)⟩
  have same := shortest_extreme_remainder_one_side hK pre tail (he a (by simp))
    (he b (by simp)) (fun eq => na (by simp [eq])) rest hmin
  rw [Set.disjoint_left]
  intro x hx hy
  have zero : sideOfChord a b x = 0 := by
    rw [segment_eq_image' ℝ] at hx
    obtain ⟨t,_,rfl⟩ := hx
    change sideOfChord a b (a+t • (b-a)) = 0
    rw [side_affine,sideOfChord_left,sideOfChord_right]; ring
  rw [segment_eq_image' ℝ] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  change sideOfChord a b (c+t • (d-c)) = 0 at zero
  rw [side_affine] at zero
  rcases same with h|h
  · exact (weighted_pos (h c (by simp [tail])) (h d (by simp [tail])) ht).ne' zero
  · have p := weighted_pos (neg_pos.mpr (h c (by simp [tail])))
      (neg_pos.mpr (h d (by simp [tail]))) ht
    linarith

/-- The two interleaved distinct upper extreme points are the actual
endpoints of the entire closed supporting face. -/
theorem supporting_face_segment {K : Set ℂ} (hc : IsCompact K) (cv : Convex ℝ K)
    {n f t : ℂ} (hn : n ≠ 0) (hf : f ∈ K.extremePoints ℝ) (ht : t ∈ K.extremePoints ℝ)
    (ne : f ≠ t) (sf : SupportsOn K n f) (st : SupportsOn K n t) :
    {x ∈ K | dot n x = dot n f} = segment ℝ f t := by
  have eq := le_antisymm (sf t ht.1) (st f hf.1)
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨a,ha,b,hb,e₁,e₂,_,u,hu,rfl⟩ :=
      compact_face_endpoints hc hn hx hx' sf
    have mem (p : ℂ) (hp : p ∈ K.extremePoints ℝ) (e : dot n p = dot n f) :
        p ∈ segment ℝ f t := by
      rcases extreme_face_eq_pair hn hf ht hp ne eq e with rfl|rfl
      · exact left_mem_segment _ _ _
      · exact right_mem_segment _ _ _
    exact convex_segment f t (mem a ha e₁) (mem b hb e₂)
      (sub_nonneg.mpr hu.2) hu.1 (by ring)
  · intro h
    refine ⟨cv.segment_subset hf.1 ht.1 h,?_⟩
    rw [segment_eq_image] at h
    obtain ⟨u,_,rfl⟩ := h
    simp only [dot_add,dot_smul,eq]; ring

/-- A common scan chosen before insertion works for a compatible pair
of tables. Key and point data belong to the common alphabet. -/
theorem two_table_scan {α κ : Type*} [LinearOrder κ]
    (key : α → κ) (p q : α → Bool) (xs ys : List α)
    (xp : ∀ i ∈ xs, p i = true) (yq : ∀ i ∈ ys, q i = true)
    (nx : xs.Nodup) (ny : ys.Nodup) (sx : xs.Pairwise (fun i j => key i ≤ key j))
    (sy : ys.Pairwise (fun i j => key i ≤ key j)) (agree : xs.filter q = ys.filter p)
    (scan : List α → List (List α))
    (comm : ∀ marks k, (scan marks).flatten.filter k = (scan (marks.filter k)).flatten) :
    ∃ zs : List α, zs.Nodup ∧ zs.Pairwise (fun i j => key i ≤ key j) ∧
      (∀ i ∈ zs, i ∈ xs ∨ i ∈ ys) ∧ zs.filter p = xs ∧ zs.filter q = ys ∧
      (scan zs).flatten.filter p = (scan xs).flatten ∧
      (scan zs).flatten.filter q = (scan ys).flatten := by
  obtain ⟨zs,hp,hq,sort,cover⟩ := interleave key p q xs ys xp yq sx sy agree
  refine ⟨zs,nodup_of_projections p q zs (by rwa [hp]) (by rwa [hq]) ?_,
    sort,cover,hp,hq,by rw [comm,hp],by rw [comm,hq]⟩
  intro i hi
  exact (cover i hi).imp (xp i) (yq i)

/-- The universal premise is used at an actual realization. Earlier
marks give only a weak inequality in genuine time. -/
theorem insertion_barrier {α : Type*} [DecidableEq α] (legal : List α → Prop)
    (time : α → ℕ) {i j : α}
    (realized : ∃ xs, legal xs ∧ i ∈ xs ∧ j ∈ xs ∧ xs.Pairwise (fun a b => time a ≤ time b))
    (forced : ∀ xs, legal xs → i ∈ xs → j ∈ xs → xs.idxOf i < xs.idxOf j) :
    time i ≤ time j := by
  obtain ⟨xs,h,hi,hj,sorted⟩ := realized
  by_contra! bad
  exact (forced xs h hi hj).asymm (idxOf_lt_of_mark_time_lt sorted hj hi bad)

private theorem ccw_step {a : ℂ} {xs : List ℂ} (h : OrientedBoundary (a::xs)) :
    OrientedBoundary (xs++[a]) := by
  intro u v w sub
  obtain ⟨l,r,eq,left,right⟩ := sublist_append_iff.mp sub
  rcases sublist_cons_iff.mp right with empty | ⟨rest,rfl,hrest⟩
  · have e : r = [] := sublist_nil.mp empty
    exact h ((show [u,v,w] <+ xs by simpa only [eq,e,append_nil] using left).cons a)
  · obtain rfl := sublist_nil.mp hrest
    have wa : w = a := by simpa using congrArg List.getLast? eq
    subst w
    have uv : [u,v] = l := by simpa [List.dropLast_concat] using congrArg List.dropLast eq
    have uv' : [u,v] <+ xs := uv.symm ▸ left
    rw [show sideOfChord u v a = sideOfChord a u v by
      simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring]
    exact h (uv'.cons₂ a)

private theorem ccw_rotate (l : List ℂ) {r : List ℂ} (h : OrientedBoundary (l++r)) :
    OrientedBoundary (r++l) := by
  induction l generalizing r with
  | nil => simpa using h
  | cons a l ih =>
    have st : OrientedBoundary (l++(r++[a])) := by
      simpa only [← append_assoc] using ccw_step (show OrientedBoundary (a::(l++r)) from h)
    simpa only [append_assoc,singleton_append] using ih st

/-- A common cyclic cut for the geometric boundary and the deletion
witness. The chronological list is unchanged. -/
theorem cut_at_vertex {boundary visit : List ℂ} {f : ℂ}
    (ho : OrientedBoundary boundary) (cy : CyclicEndRemoval boundary visit)
    (hf : f ∈ boundary) :
    ∃ l r, boundary = l ++ f::r ∧ OrientedBoundary (f::(r++l)) ∧
      CyclicEndRemoval (f::(r++l)) visit ∧ (f::(r++l)).Perm boundary := by
  obtain ⟨l,r,rfl⟩ := append_of_mem hf
  exact ⟨l,r,rfl,ccw_rotate l ho,CyclicEndRemoval.rotate_append l cy,
    (show ((f::r)++l).Perm (l++f::r) from perm_append_comm)⟩

end Bellman.Geometry
