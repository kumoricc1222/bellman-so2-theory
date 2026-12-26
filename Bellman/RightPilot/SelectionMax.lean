import Bellman.SO2.S26.AdaptiveEdgeGeometry
import Bellman.SO2.S27.EndpointOrderData

open Set

namespace Bellman.RightPilot.Selection

/-- A transition between two nonempty classes of maximizers. The classes
may contain multiple vertices, including coincident support labels. -/
theorem max_transition {ι : Type*}
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    {a b : ℝ} (hab : a ≤ b)
    (ha : s.sup' hs (fun i => f i a) ≥ t.sup' ht (fun i => f i a))
    (hb : s.sup' hs (fun i => f i b) ≤ t.sup' ht (fun i => f i b)) :
    ∃ x ∈ Icc a b, ∃ i ∈ s, ∃ j ∈ t,
      f i x = f j x ∧
      (∀ k ∈ s, f k x ≤ f i x) ∧ (∀ k ∈ t, f k x ≤ f j x) := by
  classical
  have hc : Continuous (fun x => t.sup' ht (fun i => f i x) -
      s.sup' hs (fun i => f i x)) :=
    by
      simpa only [Finset.sup'_apply] using
        (Continuous.finset_sup' ht (fun i _ => hf i)).sub
          (Continuous.finset_sup' hs (fun i _ => hf i))
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (0 : ℝ) ∈ Icc (t.sup' ht (fun i => f i a) - s.sup' hs (fun i => f i a))
      (t.sup' ht (fun i => f i b) - s.sup' hs (fun i => f i b)) from
      ⟨sub_nonpos.mpr ha, sub_nonneg.mpr hb⟩)
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hs (fun i => f i x)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup' ht (fun i => f i x)
  refine ⟨x, hx, i, hi, j, hj, ?_, ?_, ?_⟩
  · change t.sup' ht (fun i => f i x) - s.sup' hs (fun i => f i x) = 0 at he
    linarith
  · intro k hk
    exact hi' ▸ Finset.le_sup' (fun i => f i x) hk
  · intro k hk
    exact hj' ▸ Finset.le_sup' (fun i => f i x) hk

open Bellman.SO2

/-- Along a segment of normal vectors the winning class must change
through a common supporting face. No strict convexity is required. -/
theorem support_transition (s t : Finset ℂ) (hs : s.Nonempty) (ht : t.Nonempty)
    (u v : ℂ)
    (ha : s.sup' hs (dot u) ≥ t.sup' ht (dot u))
    (hb : s.sup' hs (dot v) ≤ t.sup' ht (dot v)) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ p ∈ s, ∃ q ∈ t,
      dot ((1-x) • u + x • v) p = dot ((1-x) • u + x • v) q ∧
      ∀ r ∈ s ∪ t, dot ((1-x) • u + x • v) r ≤ dot ((1-x) • u + x • v) p := by
  classical
  let f (i : ℂ) (x : ℝ) := dot ((1-x) • u + x • v) i
  have hf (i : ℂ) : Continuous (f i) := by
    have hh : Continuous (fun n : ℂ => dot n i) :=
      (continuous_dot i).congr (fun n => dot_comm i n)
    exact hh.comp (by fun_prop)
  have h0 (i : ℂ) : f i 0 = dot u i := by simp [f, dot]
  have h1 (i : ℂ) : f i 1 = dot v i := by simp [f, dot]
  obtain ⟨x, hx, p, hp, q, hq, he, hps, hqt⟩ :=
    max_transition s t hs ht f hf (by norm_num : (0:ℝ) ≤ 1)
      (by simpa only [h0] using ha) (by simpa only [h1] using hb)
  refine ⟨x, hx, p, hp, q, hq, he, ?_⟩
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · exact hps r hr
  · change f r x ≤ f p x
    exact (hqt r hr).trans_eq he.symm

/-- A tie between disjoint vertex classes gives distinct points on a
nonzero supporting line when the endpoint normals make an acute angle. -/
theorem exposed_tie (s t : Finset ℂ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hd : Disjoint s t) (u v : ℂ) (hu : 0 < dot u u) (huv : 0 < dot u v)
    (ha : s.sup' hs (dot u) ≥ t.sup' ht (dot u))
    (hb : s.sup' hs (dot v) ≤ t.sup' ht (dot v)) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ p ∈ s, ∃ q ∈ t,
      p ≠ q ∧ (1-x) • u + x • v ≠ 0 ∧
      dot ((1-x) • u + x • v) p = dot ((1-x) • u + x • v) q ∧
      ∀ r ∈ s ∪ t, dot ((1-x) • u + x • v) r ≤ dot ((1-x) • u + x • v) p := by
  obtain ⟨x, hx, p, hp, q, hq, he, hm⟩ := support_transition s t hs ht u v ha hb
  refine ⟨x, hx, p, hp, q, hq, ?_, ?_, he, hm⟩
  · intro eq
    exact Finset.disjoint_left.mp hd hp (eq ▸ hq)
  · intro eq
    have hu' : 0 < dot u u := hu
    have h : dot u ((1-x) • u + x • v) = (1-x) * dot u u + x * dot u v := by
      unfold dot
      simp [Complex.add_re, Complex.add_im, Complex.real_smul]
      <;> ring
    rw [eq] at h
    have hx0 := hx.1
    have hx1 := hx.2
    have hpos : 0 < (1-x) * dot u u + x * dot u v := by
      rcases eq_or_lt_of_le hx1 with he | he
      · rw [he]
        simpa using huv
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) hu)
          (mul_nonneg hx0 huv.le)
    have hz : dot u (0 : ℂ) = 0 := by simp [dot]
    rw [hz] at h
    linarith

/-- The selected line supports the entire convex hull, including points
outside the finite list of marked vertices. -/
theorem exposed_tie_hull (s t : Finset ℂ) (u : ℂ) {p q : ℂ}
    (hp : p ∈ s) (hq : q ∈ t) (hne : p ≠ q) (hu : u ≠ 0)
    (he : dot u p = dot u q)
    (hm : ∀ r ∈ s ∪ t, dot u r ≤ dot u p) :
    p ∈ convexHull ℝ (↑(s ∪ t) : Set ℂ) ∧
    q ∈ convexHull ℝ (↑(s ∪ t) : Set ℂ) ∧
    p ≠ q ∧ u ≠ 0 ∧ dot u p = dot u q ∧
    ∀ r ∈ convexHull ℝ (↑(s ∪ t) : Set ℂ), dot u r ≤ dot u p := by
  have hp' : p ∈ (↑(s ∪ t) : Set ℂ) := Finset.mem_union.mpr (Or.inl hp)
  have hq' : q ∈ (↑(s ∪ t) : Set ℂ) := Finset.mem_union.mpr (Or.inr hq)
  refine ⟨subset_convexHull ℝ _ hp', subset_convexHull ℝ _ hq', hne, hu, he, ?_⟩
  have hc : convexHull ℝ (↑(s ∪ t) : Set ℂ) ⊆ closedHalfPlane u (dot u p) :=
    convexHull_min (fun r hr => hm r hr) (closedHalfPlane_convex u _)
  exact fun r hr => hc hr

/-- Version using actual support witnesses at the two endpoint normals. -/
theorem select_from_witnesses (s t : Finset ℂ) (hd : Disjoint s t)
    {p q u v : ℂ} (hp : p ∈ s) (hq : q ∈ t)
    (hu : 0 < dot u u) (huv : 0 < dot u v)
    (hpu : ∀ r ∈ s ∪ t, dot u r ≤ dot u p)
    (hqv : ∀ r ∈ s ∪ t, dot v r ≤ dot v q) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ c ∈ s, ∃ d ∈ t,
      c ≠ d ∧ (1-x) • u + x • v ≠ 0 ∧
      dot ((1-x) • u + x • v) c = dot ((1-x) • u + x • v) d ∧
      ∀ r ∈ convexHull ℝ (↑(s ∪ t) : Set ℂ),
        dot ((1-x) • u + x • v) r ≤ dot ((1-x) • u + x • v) c := by
  have hs : s.Nonempty := ⟨p, hp⟩
  have ht : t.Nonempty := ⟨q, hq⟩
  have ha : t.sup' ht (dot u) ≤ s.sup' hs (dot u) := by
    apply Finset.sup'_le
    intro r hr
    exact (hpu r (Finset.mem_union.mpr (Or.inr hr))).trans (Finset.le_sup' (dot u) hp)
  have hb : s.sup' hs (dot v) ≤ t.sup' ht (dot v) := by
    apply Finset.sup'_le
    intro r hr
    exact (hqv r (Finset.mem_union.mpr (Or.inl hr))).trans (Finset.le_sup' (dot v) hq)
  obtain ⟨x, hx, c, hc, d, he, hcd, hn, hEq, hMax⟩ :=
    exposed_tie s t hs ht hd u v hu huv ha hb
  obtain ⟨_, _, _, _, _, hHull⟩ :=
    exposed_tie_hull s t ((1-x) • u + x • v) hc he hcd hn hEq hMax
  exact ⟨x, hx, c, hc, d, he, hcd, hn, hEq, hHull⟩

/-- Angular selection on the actual short arc, with its two endpoint
    normals included. Endpoint ties are allowed. -/
theorem select_angular {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty)
    (pts : ι → ℂ) (n : ℂ) (θ : ℝ) (hθ : 0 ≤ θ)
    (ha : s.sup' hs (fun i => dot (cis (Real.pi + 0) * n) (pts i)) ≥
          t.sup' ht (fun i => dot (cis (Real.pi + 0) * n) (pts i)))
    (hb : s.sup' hs (fun i => dot (cis (Real.pi + θ) * n) (pts i)) ≤
          t.sup' ht (fun i => dot (cis (Real.pi + θ) * n) (pts i))) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ i ∈ s, ∃ j ∈ t,
      dot (cis (Real.pi + σ) * n) (pts i) = dot (cis (Real.pi + σ) * n) (pts j) ∧
      ∀ k ∈ s ∪ t, dot (cis (Real.pi + σ) * n) (pts k) ≤
        dot (cis (Real.pi + σ) * n) (pts i) := by
  classical
  let f (i : ι) (σ : ℝ) := dot (cis (Real.pi + σ) * n) (pts i)
  have hf (i : ι) : Continuous (f i) := by
    have hh : Continuous (fun m : ℂ => dot m (pts i)) :=
      (continuous_dot (pts i)).congr (fun m => dot_comm (pts i) m)
    exact hh.comp ((continuous_cis.comp (by fun_prop)).mul continuous_const)
  obtain ⟨σ, hσ, i, hi, j, hj, he, hsi, htj⟩ :=
    max_transition s t hs ht f hf hθ ha hb
  refine ⟨σ, hσ, i, hi, j, hj, he, ?_⟩
  intro k hk
  rcases Finset.mem_union.mp hk with hk | hk
  · exact hsi k hk
  · exact (htj k hk).trans_eq he.symm

/-- Split a chronological visit at a time, preserving every label and
    separating already visited labels from the remaining boundary block. -/
theorem visit_partition {ι : Type*} [DecidableEq ι] (order : List ι)
    (h : order.Nodup) (k : ℕ) :
    Disjoint (order.take k).toFinset (order.drop k).toFinset ∧
    (order.take k).toFinset ∪ (order.drop k).toFinset = order.toFinset := by
  have hn : ((order.take k) ++ (order.drop k)).Nodup := by
    simpa only [List.take_append_drop] using h
  constructor
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (List.nodup_append.mp hn).2.2 (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hb)
  · rw [← List.toFinset_append, List.take_append_drop]

/-- Membership at a specific chronological index determines the side of
    the partition, including the convention that index k is unvisited. -/
theorem visit_side {ι : Type*} [DecidableEq ι] (order : List ι)
    (h : order.Nodup) (k j : ℕ) (hj : j < order.length) :
    order[j] ∈ (order.take k).toFinset ↔ j < k := by
  constructor
  · intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    have hi' : i < order.length := by
      have := hi
      simp only [List.length_take] at this
      omega
    have he' : order[i] = order[j] := by simpa only [List.getElem_take] using he
    have hij : i = j := congrArg Fin.val
      ((List.nodup_iff_injective_get.mp h) (show order.get ⟨i, hi'⟩ = order.get ⟨j, hj⟩ from he'))
    have := hi
    simp only [List.length_take] at this
    omega
  · intro hjk
    apply List.mem_toFinset.mpr
    have hi : j < (order.take k).length := by simp only [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨j, hi, by simp only [List.getElem_take]⟩

/-- Apply angular selection to the actual chronological prefix and suffix.
    Endpoint witnesses certify the needed dominance over the full visit.
    This also covers a cut at a repeated geometric point with distinct labels. -/
theorem select_at_visit {ι : Type*} [DecidableEq ι] (order : List ι)
    (hn : order.Nodup) (k : ℕ) (pts : ι → ℂ) (n : ℂ) (θ : ℝ) (hθ : 0 ≤ θ)
    {i j : ι} (hi : i ∈ (order.take k).toFinset) (hj : j ∈ (order.drop k).toFinset)
    (hiMax : ∀ l ∈ order.toFinset, dot (cis (Real.pi + 0) * n) (pts l) ≤
      dot (cis (Real.pi + 0) * n) (pts i))
    (hjMax : ∀ l ∈ order.toFinset, dot (cis (Real.pi + θ) * n) (pts l) ≤
      dot (cis (Real.pi + θ) * n) (pts j)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c ∈ (order.take k).toFinset, ∃ d ∈ (order.drop k).toFinset,
      c ≠ d ∧ dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts d) ∧
      ∀ l ∈ order.toFinset, dot (cis (Real.pi + σ) * n) (pts l) ≤
        dot (cis (Real.pi + σ) * n) (pts c) := by
  classical
  obtain ⟨hd, hu⟩ := visit_partition order hn k
  have ha : (order.drop k).toFinset.sup' ⟨j, hj⟩
      (fun l => dot (cis (Real.pi + 0) * n) (pts l)) ≤
      (order.take k).toFinset.sup' ⟨i, hi⟩
      (fun l => dot (cis (Real.pi + 0) * n) (pts l)) := by
    apply Finset.sup'_le
    intro l hl
    exact (hiMax l (hu ▸ Finset.mem_union.mpr (Or.inr hl))).trans
      (Finset.le_sup' (fun l => dot (cis (Real.pi + 0) * n) (pts l)) hi)
  have hb : (order.take k).toFinset.sup' ⟨i, hi⟩
      (fun l => dot (cis (Real.pi + θ) * n) (pts l)) ≤
      (order.drop k).toFinset.sup' ⟨j, hj⟩
      (fun l => dot (cis (Real.pi + θ) * n) (pts l)) := by
    apply Finset.sup'_le
    intro l hl
    exact (hjMax l (hu ▸ Finset.mem_union.mpr (Or.inl hl))).trans
      (Finset.le_sup' (fun l => dot (cis (Real.pi + θ) * n) (pts l)) hj)
  obtain ⟨σ, hσ, c, hc, d, he, hEq, hMax⟩ :=
    select_angular (order.take k).toFinset (order.drop k).toFinset ⟨i, hi⟩ ⟨j, hj⟩ pts n θ hθ ha hb
  exact ⟨σ, hσ, c, hc, d, he, fun h => Finset.disjoint_left.mp hd hc (h ▸ he),
    hEq, fun l hl => hMax l (hu.symm ▸ hl)⟩

/-- For distinct visited vertices, the transition is a genuine supporting
    segment in the plane. Labels at the same vertex must first be grouped. -/
theorem select_vertex_edge {ι : Type*} [DecidableEq ι] (order : List ι)
    (hn : order.Nodup) (k : ℕ) (pts : ι → ℂ)
    (hinj : Set.InjOn pts (↑order.toFinset : Set ι))
    (n : ℂ) (hn' : n ≠ 0) (θ : ℝ) (hθ : 0 ≤ θ)
    {i j : ι} (hi : i ∈ (order.take k).toFinset) (hj : j ∈ (order.drop k).toFinset)
    (hiMax : ∀ l ∈ order.toFinset, dot (cis (Real.pi + 0) * n) (pts l) ≤
      dot (cis (Real.pi + 0) * n) (pts i))
    (hjMax : ∀ l ∈ order.toFinset, dot (cis (Real.pi + θ) * n) (pts l) ≤
      dot (cis (Real.pi + θ) * n) (pts j)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c ∈ (order.take k).toFinset, ∃ d ∈ (order.drop k).toFinset,
      pts c ≠ pts d ∧ cis (Real.pi + σ) * n ≠ 0 ∧
      dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts d) ∧
      ∀ r ∈ convexHull ℝ (pts '' (↑order.toFinset : Set ι)),
        dot (cis (Real.pi + σ) * n) r ≤ dot (cis (Real.pi + σ) * n) (pts c) := by
  obtain ⟨σ, hσ, c, hc, d, hd, hcd, he, hm⟩ :=
    select_at_visit order hn k pts n θ hθ hi hj hiMax hjMax
  have hc' : c ∈ order.toFinset := List.mem_toFinset.mpr
    ((List.take_sublist k order).subset (List.mem_toFinset.mp hc))
  have hd' : d ∈ order.toFinset := List.mem_toFinset.mpr
    ((List.drop_sublist k order).subset (List.mem_toFinset.mp hd))
  have hnormal : cis (Real.pi + σ) * n ≠ 0 := by
    apply mul_ne_zero _ hn'
    intro h
    have := norm_cis (Real.pi + σ)
    rw [h, norm_zero] at this
    norm_num at this
  have hcne : pts c ≠ pts d := fun h => hcd (hinj hc' hd' h)
  refine ⟨σ, hσ, c, hc, d, hd, hcne, hnormal, he, ?_⟩
  have hh : convexHull ℝ (pts '' (↑order.toFinset : Set ι)) ⊆
      closedHalfPlane (cis (Real.pi + σ) * n) (dot (cis (Real.pi + σ) * n) (pts c)) :=
    convexHull_min (by rintro _ ⟨l, hl, rfl⟩; exact hm l hl) (closedHalfPlane_convex _ _)
  exact fun r hr => hh hr

/-- The cut may be specified by actual visit times, as in the geometric
    traversal. In particular one can cut immediately after F, with the
    two endpoint witnesses on opposite sides of that time. -/
theorem select_at_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → ℂ) (hinj : Function.Injective pts)
    (visit : ι → ℕ) (k : ℕ) (n : ℂ) (hn : n ≠ 0) (θ : ℝ) (hθ : 0 ≤ θ)
    {i j : ι} (hi : visit i ≤ k) (hj : k < visit j)
    (hiMax : ∀ l, dot (cis (Real.pi + 0) * n) (pts l) ≤
      dot (cis (Real.pi + 0) * n) (pts i))
    (hjMax : ∀ l, dot (cis (Real.pi + θ) * n) (pts l) ≤
      dot (cis (Real.pi + θ) * n) (pts j)) :
    ∃ σ ∈ Icc (0 : ℝ) θ, ∃ c d : ι,
      visit c ≤ k ∧ k < visit d ∧ pts c ≠ pts d ∧ cis (Real.pi + σ) * n ≠ 0 ∧
      dot (cis (Real.pi + σ) * n) (pts c) = dot (cis (Real.pi + σ) * n) (pts d) ∧
      ∀ r ∈ convexHull ℝ (Set.range pts),
        dot (cis (Real.pi + σ) * n) r ≤ dot (cis (Real.pi + σ) * n) (pts c) := by
  classical
  let s := Finset.univ.filter (fun l => visit l ≤ k)
  let t := Finset.univ.filter (fun l => k < visit l)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hall (l : ι) : l ∈ s ∪ t := by
    rcases le_or_gt (visit l) k with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have ha : s.sup' ⟨i, his⟩ (fun l => dot (cis (Real.pi + 0) * n) (pts l)) ≥
      t.sup' ⟨j, hjt⟩ (fun l => dot (cis (Real.pi + 0) * n) (pts l)) := by
    apply Finset.sup'_le
    intro l hl
    exact (hiMax l).trans (Finset.le_sup' (fun l => dot (cis (Real.pi + 0) * n) (pts l)) his)
  have hb : s.sup' ⟨i, his⟩ (fun l => dot (cis (Real.pi + θ) * n) (pts l)) ≤
      t.sup' ⟨j, hjt⟩ (fun l => dot (cis (Real.pi + θ) * n) (pts l)) := by
    apply Finset.sup'_le
    intro l hl
    exact (hjMax l).trans (Finset.le_sup' (fun l => dot (cis (Real.pi + θ) * n) (pts l)) hjt)
  obtain ⟨σ, hσ, c, hc, d, hd, he, hm⟩ :=
    select_angular s t ⟨i, his⟩ ⟨j, hjt⟩ pts n θ hθ ha hb
  have hc' : visit c ≤ k := (Finset.mem_filter.mp hc).2
  have hd' : k < visit d := (Finset.mem_filter.mp hd).2
  have hne : pts c ≠ pts d := fun h => by have := hinj h; subst d; omega
  have hnormal : cis (Real.pi + σ) * n ≠ 0 := by
    apply mul_ne_zero _ hn
    intro h
    have hh := norm_cis (Real.pi + σ)
    rw [h, norm_zero] at hh
    norm_num at hh
  have hh : convexHull ℝ (Set.range pts) ⊆
      closedHalfPlane (cis (Real.pi + σ) * n) (dot (cis (Real.pi + σ) * n) (pts c)) :=
    convexHull_min (by rintro _ ⟨l, rfl⟩; exact hm l (hall l)) (closedHalfPlane_convex _ _)
  exact ⟨σ, hσ, c, d, hc', hd', hne, hnormal, he, fun r hr => hh hr⟩

/-- The certified template projection forces r (label 15) to have been
    visited when F (24) is visited and M (12) is still unvisited. -/
theorem r_before_cut (visit : Fin 25 → ℕ) (k : ℕ)
    (hF : visit 24 ≤ k) (hM : k < visit 12)
    (hmask : ∃ mask, (mask ∈ Bellman.SO2.S27.EndpointOrder.masks 10 ∨ mask = 0) ∧
      ∃ flip : Bool, ∀ i ∈ Bellman.SO2.S27.EndpointOrder.alphabet 10,
        (mask.testBit i.val = true ↔ if flip then k < visit i else visit i ≤ k)) :
    visit 15 ≤ k := by
  obtain ⟨mask, hm, flip, hf⟩ := hmask
  have finite : ∀ m ∈ (0 :: Bellman.SO2.S27.EndpointOrder.exactMasks),
      m.testBit 24 = false ∧ (m.testBit 12 = true → m.testBit 15 = false) := by
    decide
  have hm' : mask ∈ (0 :: Bellman.SO2.S27.EndpointOrder.exactMasks) := by
    rcases hm with hm | hm
    · exact List.mem_cons_of_mem _ (by simpa [Bellman.SO2.S27.EndpointOrder.masks] using hm)
    · simp [hm]
  obtain ⟨h24, h12⟩ := finite mask hm'
  have a24 := hf 24 (by decide)
  have a12 := hf 12 (by decide)
  have a15 := hf 15 (by decide)
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte] at a24 a12 a15
    have : mask.testBit 24 = true := a24.mpr hF
    rw [h24] at this
    contradiction
  · simp only [↓reduceIte] at a24 a12 a15
    have h12' : mask.testBit 12 = true := a12.mpr hM
    have h15' := h12 h12'
    by_contra! h
    have hb := a15.mpr h
    change mask.testBit 15 = true at hb
    rw [h15'] at hb
    contradiction

/-- At an interior angular tie, the initial normal determines tangential
    order. A point dominating at angle zero is on the lower tangent side. -/
theorem tangent_of_initial {n c d : ℂ} {σ : ℝ} (hσ : 0 < σ) (hπ : σ < Real.pi)
    (htie : dot (cis (Real.pi + σ) * n) c = dot (cis (Real.pi + σ) * n) d)
    (hstart : dot (cis (Real.pi + 0) * n) d < dot (cis (Real.pi + 0) * n) c) :
    dot (Complex.I * (cis (Real.pi + σ) * n)) c <
      dot (Complex.I * (cis (Real.pi + σ) * n)) d := by
  have h (v : ℂ) :
      dot (cis (Real.pi + 0) * n) v =
        Real.cos σ * dot (cis (Real.pi + σ) * n) v -
        Real.sin σ * dot (Complex.I * (cis (Real.pi + σ) * n)) v := by
    have hr : cis (Real.pi + σ) * n = cis σ * (cis Real.pi * n) := by
      rw [add_comm Real.pi σ, cis_add, mul_assoc]
    rw [hr, add_zero]
    generalize cis Real.pi * n = u
    unfold dot
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      cis_re, cis_im]
    linear_combination -(u.re * v.re + u.im * v.im) * (Real.sin_sq_add_cos_sq σ)
  have hc := h c
  have hd := h d
  have hs : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ hπ
  rw [htie] at hc
  nlinarith only [hc, hd, hstart, hs]

end Bellman.RightPilot.Selection
