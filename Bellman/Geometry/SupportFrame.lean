import Bellman.Geometry.Traversal
import Bellman.Triangle.Scale
import Bellman.Triangle.Lower

open Set List Bellman.SO2 Bellman.General
open scoped ComplexConjugate Classical
namespace Bellman.Geometry

/-- The exact positive gap to the next lower level controls loss of
support under a perturbation. The lower face uses the same result at -n. -/
theorem support_gap {S : Set ℂ} (fin : S.Finite) {n x y : ℂ}
    (hx : x ∈ S) (h : SupportsOn S n x) (hy : y ∈ S) (strict : dot n y < dot n x)
    {D : ℝ} (bound : ∀ z ∈ S, ‖z‖ ≤ D) :
    ∃ g : ℝ, 0 < g ∧ (∃ z ∈ S, g = dot n x - dot n z) ∧
      (∀ z ∈ S, dot n z < dot n x → ∀ u,
        g - 2*D*‖u-n‖ ≤ dot u x - dot u z) ∧
      ∀ u, 2*D*‖u-n‖ < g → ∀ z ∈ S, SupportsOn S u z → SupportsOn S n z := by
  let A := {z ∈ S | dot n z < dot n x}
  have fa : A.Finite := fin.subset (fun _ hz => hz.1)
  obtain ⟨a,ha,hm⟩ := fa.isCompact.exists_isMaxOn (show A.Nonempty from ⟨y,hy,strict⟩)
    (continuous_dot n).continuousOn
  let g := dot n x - dot n a
  have gap (z : ℂ) (hz : z ∈ S) (low : dot n z < dot n x) (u : ℂ) :
      g - 2*D*‖u-n‖ ≤ dot u x - dot u z := by
    have q : dot n z ≤ dot n a := hm (show z ∈ A from ⟨hz,low⟩)
    have upper := (dot_le (u-n) (z-x)).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le z x).trans (show ‖z‖ + ‖x‖ ≤ 2*D by linarith [bound x hx,bound z hz]))
      (norm_nonneg _))
    rw [sub_dot,dot_sub,dot_sub] at upper
    unfold g; linarith
  refine ⟨g,sub_pos.mpr ha.2,⟨a,ha.1,rfl⟩,gap,?_⟩
  intro u pert z hz supp w hw
  rcases (h z hz).eq_or_lt with eq|low
  · exact (h w hw).trans_eq eq.symm
  · exfalso; linarith [gap z hz low u,supp x hx]

theorem rotated_length {q : ℂ} (hq : ‖q‖ = 1) (xs : List ℂ) :
    chainLength (xs.map (q*·)) = chainLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [map_cons,chainLength,← mul_sub,norm_mul,hq,one_mul] at ih ⊢
      rw [ih]

private theorem rotated_minimum {q : ℂ} (hq : ‖q‖ = 1) {xs : List ℂ}
    (h : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    ∀ ys, ys.Perm (xs.map (q*·)) → chainLength (xs.map (q*·)) ≤ chainLength ys := by
  intro ys hp
  have back := hp.map (conj q*·)
  have id (z : ℂ) : conj q * (q*z) = z := by
    rw [← mul_assoc,mul_comm (conj q),unit_mul_conj hq,one_mul]
  simp only [map_map,Function.comp_def,id] at back
  rw [show xs.map (fun x => x) = xs by simp] at back
  have got := h _ back
  rw [rotated_length (by simp [hq] : ‖conj q‖ = 1)] at got
  rw [rotated_length hq]
  exact got

/-- Rotate the common normal to +i, then reverse the *whole* traversal
when required. The sublist gives chronological order without a choice of
parametrization. The new order still minimizes over all permutations. -/
theorem support_frame (T : Forest) {xs : List ℂ} {n f m t : ℂ}
    (unit : ‖n‖ = 1) (sub : [f,m,t] <+ xs) (ne : f ≠ t)
    (hf : SupportsOn (nodes xs) n f) (ht : SupportsOn (nodes xs) n t)
    (hm : SupportsOn (nodes xs) (-n) m) :
    ∃ (q : ℂ) (ys : List ℂ) (a b : ℂ), ‖q‖ = 1 ∧ q*n = Complex.I ∧
      ((ys = xs.map (q*·) ∧ a = q*f ∧ b = q*t) ∨
       (ys = (xs.map (q*·)).reverse ∧ a = q*t ∧ b = q*f)) ∧
      [a,q*m,b] <+ ys ∧ b.re < a.re ∧
      SupportsOn (nodes ys) Complex.I a ∧ SupportsOn (nodes ys) Complex.I b ∧
      SupportsOn (nodes ys) (-Complex.I) (q*m) ∧
      chainLength ys = chainLength xs ∧ T.m (nodes ys) = T.m (nodes xs) ∧
      ((∀ zs, zs.Perm xs → chainLength xs ≤ chainLength zs) →
        ∀ zs, zs.Perm ys → chainLength ys ≤ chainLength zs) := by
  let q := Complex.I * conj n
  let zs := xs.map (q*·)
  have hq : ‖q‖ = 1 := by simp [q,norm_mul,unit]
  have hn : q*n = Complex.I := by
    rw [show q = Complex.I * conj n from rfl,mul_assoc,mul_comm (conj n),unit_mul_conj unit,mul_one]
  have dotEq (x : ℂ) : dot Complex.I (q*x) = dot n x := by
    rw [dot_mul_right,show conj q * Complex.I = n by
      rw [← hn,← mul_assoc,mul_comm (conj q),unit_mul_conj hq,one_mul]]
  have up (x : ℂ) (h : SupportsOn (nodes xs) n x) :
      SupportsOn (nodes zs) Complex.I (q*x) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    rw [dotEq,dotEq]
    exact h z hz
  have low : SupportsOn (nodes zs) (-Complex.I) (q*m) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    rw [neg_dot,neg_dot,dotEq,dotEq,← neg_dot,← neg_dot]
    exact hm z hz
  have se : [q*f,q*m,q*t] <+ zs := sub.map (q*·)
  have le := up f hf (q*t) (se.subset (by simp))
  have ge := up t ht (q*f) (se.subset (by simp))
  have eq : (q*t).im = (q*f).im := by simpa [dot] using le_antisymm le ge
  have diff : (q*t).re ≠ (q*f).re := by
    intro h
    have nonzero : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
    exact ne (mul_left_cancel₀ nonzero (Complex.ext h eq).symm)
  have image : nodes zs = (q*·) '' nodes xs := by
    ext z; simp [nodes,zs]
  have sc : T.m (nodes zs) = T.m (nodes xs) := by
    have hn' : (nodes xs).Nonempty := ⟨f,sub.subset (by simp)⟩
    rw [image]
    simpa using T.similarity (compact_nodes xs) hn' hq 0 (show (0:ℝ) ≤ 1 by norm_num)
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact ⟨q,zs,q*f,q*t,hq,hn,.inl ⟨rfl,rfl,rfl⟩,se,lt,up _ hf,up _ ht,low,
      rotated_length hq xs,sc,fun h => rotated_minimum hq h⟩
  · have rev : nodes zs.reverse = nodes zs := by ext; simp [nodes]
    refine ⟨q,zs.reverse,q*t,q*f,hq,hn,.inr ⟨rfl,rfl,rfl⟩,se.reverse,gt,?_⟩
    rw [rev,chainLength_reverse]
    refine ⟨up _ ht,up _ hf,low,rotated_length hq xs,sc,?_⟩
    intro h ys hp
    exact rotated_minimum hq h ys (hp.trans (List.reverse_perm zs))

end Bellman.Geometry
