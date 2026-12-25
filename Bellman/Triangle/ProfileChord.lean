import Bellman.Triangle.Profile

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A geometric cut is either an end of the chosen lift or the unique
supporting face between the two blocks. -/
def Located (S : Set ℂ) (c : ℝ) (pre post : List ℂ) (t : ℝ) : Prop :=
  Separates S c pre post t ∧
  ((pre = [] ∧ t = c) ∨ (post = [] ∧ t = c+2*Real.pi) ∨
    ∃ a ∈ pre, ∃ b ∈ post, a ≠ b ∧
      ∀ z ∈ S, dot (cis t) z = support S (cis t) ↔ z = a ∨ z = b)

/-- Relation between one lifted prefix and the same prefix after rotation. -/
def ShiftCut (l r before after : List ℂ) : Prop :=
  after = l ++ before ∨ before = r ++ after

/-- The two cuts are tied to the same true remaining block, including
the common rotation. This witness permits arbitrary subsequent filters. -/
def TraceBlock (boundary p q tail : List ℂ) : Prop :=
  ∃ l r pre block post, boundary = l ++ r ∧ r ++ l = pre ++ block ++ post ∧
    block.Perm tail ∧ ShiftCut l r pre p ∧ ShiftCut l r (pre++block) q

/-- A cut in a cyclically rotated list is a cut in the original list
up to the common offset. This includes wrapping through the origin. -/
theorem restore_seam (μ : Measure Ω) (F : ℂ → Ω → ℂ) {l r p d : List ℂ}
    (rot : r ++ l = p ++ d) (bal : G μ F (l++r) = 0) :
    ∃ q s, l ++ r = q ++ s ∧ ShiftCut l r p q ∧ G μ F q = G μ F p + G μ F l := by
  rcases List.append_eq_append_iff.mp rot with ⟨u,rfl,h⟩|⟨u,rfl,h⟩
  · refine ⟨u,d++r,?_,Or.inr rfl,?_⟩
    · rw [h,List.append_assoc]
    · simp only [G,List.map_append,List.sum_append] at bal ⊢
      rw [eq_neg_of_add_eq_zero_right bal]
      abel
  · refine ⟨l++p,u,by simp only [List.append_assoc],Or.inl rfl,?_⟩
    simp only [G,List.map_append,List.sum_append]
    abel

/-- Every boundary prefix, including the empty and full ones, is an
actual angular integral cut. The angle is chosen before the measure data. -/
theorem prefix_angle (μ : Measure Ω)
    {S K : Set ℂ} {pre post : List ℂ} (hS : S = {x | x ∈ pre ++ post})
    (nd : (pre ++ post).Nodup) (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ)
    {cut : ℝ} (hc : ∀ x ∈ S, ¬ StrictSupportOn S (cis cut) x)
    (angle : ℂ → ℝ) (rep : ∀ x ∈ S, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn S (cis (angle x)) x)
    (ord : (pre ++ post).Pairwise (fun x y => angle x < angle y)) :
    ∃ t ∈ Icc cut (cut+2*Real.pi), Located S cut pre post t ∧
      ∀ (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ),
        (∀ z ∈ S, Integrable (F z) μ) →
        (∀ᵐ w ∂μ, θ w ∈ Ioc cut (cut+2*Real.pi) ∧
          ((pre++post).map (fun z => F z w)).sum = V w ∧
          ∀ z ∈ S, F z w ≠ 0 → SupportsOn S (cis (θ w)) z) →
        G μ F pre = profile μ cut θ V F pre t := by
  have width : cut ≤ cut+2*Real.pi := by linarith [Real.pi_pos]
  by_cases hp : pre = []
  · subst pre
    refine ⟨cut,⟨le_rfl,width⟩,⟨⟨by simp,fun _ _ _ h _ => h.1.le⟩,.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro θ V F hi h
    rw [g_integral μ F [] (by simp)]
    apply integral_congr_ae
    filter_upwards [h] with w hw
    simp [not_lt.mpr hw.1.1.le]
  by_cases hq : post = []
  · subst post
    refine ⟨cut+2*Real.pi,⟨width,le_rfl⟩,⟨⟨fun _ _ _ h _ => h.2.le,by simp⟩,.inr (.inl ⟨rfl,rfl⟩)⟩,?_⟩
    intro θ V F hi h
    rw [g_integral μ F pre (fun z hz => hi z (by rw [hS]; simpa using hz))]
    apply integral_congr_ae
    filter_upwards [h] with w hw
    rcases hw.1.2.eq_or_lt with hn|hn
    · simp [hn]
    · simpa [hn,hn.ne] using hw.2.1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil pre hp
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil post hq
  have hxs : x ∈ S := by rw [hS]; exact List.mem_append_left _ hx
  have hys : y ∈ S := by rw [hS]; exact List.mem_append_right _ hy
  have k : IsCompact S := by rw [hS]; exact (List.finite_toSet _).isCompact
  have att (z : ℂ) (hz : z ∈ S) : dot (cis (angle z)) z = support S (cis (angle z)) := by
    apply le_antisymm (dot_le_support k hz _)
    apply support_le ⟨z,hz⟩
    intro w hw
    by_cases a : w = z
    · exact le_of_eq (congrArg _ a)
    · exact ((rep z hz).2 w hw a).le
  obtain ⟨t,ht,a,hA,b,hB,ne,edge,sep,h⟩ := profile_split μ hS nd he hc angle rep ord hx hy
    (rep x hxs).1 (rep y hys).1 (att x hxs) (att y hys)
  exact ⟨t,⟨(rep x hxs).1.1.le.trans ht.1,ht.2.trans (rep y hys).1.2.le⟩,
    ⟨sep,.inr (.inr ⟨a,hA,b,hB,ne,edge⟩)⟩,h⟩

/-- The tail of every true visit prefix is a signed difference of two
angular integrals. The proof constructs the sorted normal order and both
cuts from a shortest extreme traversal. -/
theorem angular_tail_fixed (μ : Measure Ω) {xs : List ℂ}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut : ℝ} (hc : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ)
    (hi : ∀ z ∈ xs, Integrable (F z) μ)
    (src : ∀ᵐ w ∂μ, θ w ∈ Ioc cut (cut+2*Real.pi) ∧
      (xs.map (fun z => F z w)).sum = V w ∧
      ∀ z ∈ xs, F z w ≠ 0 → SupportsOn {x | x ∈ xs} (cis (θ w)) z)
    (bal : G μ F xs = 0) (hne : xs ≠ []) :
    ∃ boundary, boundary.Perm xs ∧ OrientedBoundary boundary ∧
    (∃ angle : ℂ → ℝ, boundary.Pairwise (fun x y => angle x < angle y) ∧
      ∀ x ∈ xs, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
        StrictSupportOn {z | z ∈ xs} (cis (angle x)) x) ∧
    ∀ j, 0 < j → j ≤ xs.length → ∃ p q s d u v,
      boundary = p ++ s ∧ boundary = q ++ d ∧
      u ∈ Icc cut (cut+2*Real.pi) ∧ v ∈ Icc cut (cut+2*Real.pi) ∧
      TraceBlock boundary p q (xs.drop j) ∧
      Located {x | x ∈ xs} cut p s u ∧ Located {x | x ∈ xs} cut q d v ∧
      G μ F (xs.drop j) = profile μ cut θ V F q v - profile μ cut θ V F p u := by
  obtain ⟨b,ang,hb,ho,hs,ha⟩ := sort_vertices_at_cut hn he hc
  have cy := cyclic_endRemoval_of_shortest (convex_convexHull ℝ {x | x ∈ xs})
    ho hb.symm hne hn he hmin
  refine ⟨b,hb,ho,⟨ang,hs,ha⟩,?_⟩
  intro j hj hj'
  obtain ⟨l,r,a,pre,block,post,hb',hr,hperm,eq⟩ := Bellman.General.cut μ cy F hj hj'
  let L := l ++ [a]
  have base : b = L ++ r := by simp [L,hb']
  have zero : G μ F (L ++ r) = 0 := by
    rw [← base]
    exact ((hb.map _).sum_eq).trans bal
  have rot : r ++ L = pre ++ block ++ (post ++ [a]) := by
    dsimp only [L]
    rw [← List.append_assoc,hr,List.append_assoc (pre++block)]
  obtain ⟨p,s,hp,sp,ep⟩ := restore_seam μ F (p := pre) (d := block ++ (post ++ [a]))
    (by simpa only [List.append_assoc] using rot) zero
  obtain ⟨q,d,hq,sq,eq'⟩ := restore_seam μ F rot zero
  have realize (m n : List ℂ) (hm : b = m ++ n) :
      ∃ u ∈ Icc cut (cut+2*Real.pi), Located {x | x ∈ xs} cut m n u ∧
      G μ F m = profile μ cut θ V F m u := by
    have perm : (m++n).Perm xs := hm ▸ hb
    have seteq : {x | x ∈ xs} = {x | x ∈ m++n} := Set.ext (fun _ => perm.mem_iff.symm)
    obtain ⟨u,hu,loc,h⟩ := prefix_angle μ seteq (hn.perm perm.symm) he hc ang ha (hm ▸ hs)
    refine ⟨u,hu,loc,h θ V F hi ?_⟩
    filter_upwards [src] with w hw
    exact ⟨hw.1,(perm.map _).sum_eq.trans hw.2.1,hw.2.2⟩
  obtain ⟨u,hu,lu,eu⟩ := realize p s (base.trans hp)
  obtain ⟨v,hv,lv,ev⟩ := realize q d (base.trans hq)
  refine ⟨p,q,s,d,u,v,base.trans hp,base.trans hq,hu,hv,
    ⟨L,r,pre,block,post++[a],base,rot,hperm,sp,sq⟩,lu,lv,?_⟩
  rw [← eu,← ev,ep,eq',eq]
  abel

theorem angular_tail (μ : Measure Ω) {xs : List ℂ}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut : ℝ} (hc : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ)
    (hi : ∀ z ∈ xs, Integrable (F z) μ)
    (src : ∀ᵐ w ∂μ, θ w ∈ Ioc cut (cut+2*Real.pi) ∧
      (xs.map (fun z => F z w)).sum = V w ∧
      ∀ z ∈ xs, F z w ≠ 0 → SupportsOn {x | x ∈ xs} (cis (θ w)) z)
    (bal : G μ F xs = 0) {j : ℕ} (hj : 0 < j) (hj' : j ≤ xs.length) :
    ∃ boundary p q s d u v, boundary.Perm xs ∧ OrientedBoundary boundary ∧
      boundary = p ++ s ∧ boundary = q ++ d ∧
      u ∈ Icc cut (cut+2*Real.pi) ∧ v ∈ Icc cut (cut+2*Real.pi) ∧
      TraceBlock boundary p q (xs.drop j) ∧
      Located {x | x ∈ xs} cut p s u ∧ Located {x | x ∈ xs} cut q d v ∧
      G μ F (xs.drop j) = profile μ cut θ V F q v - profile μ cut θ V F p u := by
  have hne : xs ≠ [] := by intro h; simp [h] at hj'; omega
  obtain ⟨b,hb,ho,_,cuts⟩ := angular_tail_fixed μ hn he hmin hc θ V F hi src bal hne
  obtain ⟨p,q,s,d,u,v,rest⟩ := cuts j hj hj'
  exact ⟨b,p,q,s,d,u,v,hb,ho,rest⟩

end Bellman.General
