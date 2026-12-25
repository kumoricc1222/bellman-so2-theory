import Bellman.Triangle.ClosedMarks
import Bellman.Geometry.Transitions

open Set List Bellman.SO2
namespace Bellman.Geometry

/-- Two contacts at a common normal may use a zero-width window precisely
in forward tangential order. Every intermediate vertex would contradict
strict counterclockwise orientation. -/
theorem forward_face_arc {a b n : ℂ} {mid tail : List ℂ}
    (ho : OrientedBoundary (a :: (mid ++ b::tail)))
    (ha : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} n a)
    (hb : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} n b)
    (forward : dot (Complex.I*n) a < dot (Complex.I*n) b) :
    mid = [] := by
  cases mid with
  | nil => rfl
  | cons x xs =>
    have st : 0 < sideOfChord a x b :=
      ho (((singleton_sublist.mpr (show b ∈ xs ++ b::tail by simp)).cons₂ x).cons₂ a)
    have eq : dot n (b-a) = 0 := by
      rw [dot_sub]; exact sub_eq_zero.mpr
        (le_antisymm (ha b (by simp)) (hb a (by simp)))
    have ne : n ≠ 0 := by intro h; simp [h,dot] at forward
    have neg : dot n (x-a) ≤ 0 := by rw [dot_sub]; exact sub_nonpos.mpr (ha x (by simp))
    have pos : 0 < dot (Complex.I*n) (b-a) := by rw [dot_sub]; exact sub_pos.mpr forward
    have id : ‖n‖^2 * sideOfChord a x b =
        dot n (x-a)*dot (Complex.I*n) (b-a) - dot n (b-a)*dot (Complex.I*n) (x-a) := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
    rw [eq,zero_mul,sub_zero] at id
    exact False.elim ((not_le_of_gt (mul_pos (pow_pos (norm_pos_iff.mpr ne) 2) st))
      (id.trans_le (mul_nonpos_of_nonpos_of_nonneg neg pos.le)))

private theorem normal_edge {pre post : List ℂ} {x y : ℂ}
    (ho : OrientedBoundary (pre ++ x::y::post)) (ne : x ≠ y) (l : ℝ) :
    let S := {z | z ∈ pre ++ x::y::post}
    ∃ t ∈ Ico l (l+2*Real.pi), SupportsOn S (cis t) x ∧ SupportsOn S (cis t) y ∧
      ∃ c : ℝ, 0 < c ∧ -(Complex.I*(y-x)) = c • cis t := by
  let n := -(Complex.I*(y-x))
  have nz : n ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))
  have hp := mul_pos two_pos Real.pi_pos
  let t := toIcoMod hp l n.arg
  have eq : n = ‖n‖ • cis t := by
    have a : cis t = cis n.arg := by
      rw [← toIcoMod_add_toIcoDiv_zsmul hp l n.arg]
      exact (cis_periodic.zsmul (toIcoDiv hp l n.arg) t).symm
    rw [a]; simpa only [cis,Complex.real_smul] using (Complex.norm_mul_exp_arg_mul_I n).symm
  have pos := norm_pos_iff.mpr nz
  have self : dot n x = dot n y := by simp [n,dot,Complex.mul_re,Complex.mul_im]; ring
  have sx : SupportsOn {z | z ∈ pre ++ x::y::post} (cis t) x := by
    intro z hz
    have side : 0 ≤ sideOfChord x y z := by
      rcases mem_append.mp hz with h|h
      · have st : 0 < sideOfChord z x y := ho ((singleton_sublist.mpr h).append
          (((nil_sublist post).cons₂ y).cons₂ x))
        rw [show sideOfChord x y z = sideOfChord z x y by
          simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring]
        exact st.le
      rcases mem_cons.mp h with e|h
      · simp [e]
      rcases mem_cons.mp h with e|h
      · simp [e]
      exact (ho ((((singleton_sublist.mpr h).cons₂ y).cons₂ x).trans
        (sublist_append_right _ _))).le
    have a : dot n z ≤ dot n x := by
      rw [sideOfChord,dot_sub] at side
      unfold n; rw [neg_dot,neg_dot]; linarith
    rw [eq,smul_dot,smul_dot] at a
    exact le_of_mul_le_mul_left a pos
  have tie : dot (cis t) x = dot (cis t) y := by
    rw [eq,smul_dot,smul_dot] at self
    exact mul_left_cancel₀ pos.ne' self
  exact ⟨t,toIcoMod_mem_Ico hp l n.arg,sx,fun z hz => (sx z hz).trans_eq tie,‖n‖,pos,eq⟩

private theorem direct_window {a b : ℂ} {l r t c : ℝ}
    (lt : l < r) (turn : t < l+2*Real.pi) (pc : 0 < c)
    (eq : -(Complex.I*(b-a)) = c • cis t)
    (ha : dot (cis l) b ≤ dot (cis l) a) (hb : dot (cis r) a ≤ dot (cis r) b) :
    t ≤ r := by
  have id (u : ℝ) : dot (cis u) (b-a) = c * Real.sin (u-t) := by
    rw [← cross_cis,show c * cross (cis t) (cis u) = cross (c • cis t) (cis u) by
      simp [cross]; ring,← eq]
    simp [cross,dot,Complex.mul_re,Complex.mul_im]; ring
  have h1 := id l
  have h2 := id r
  rw [dot_sub] at h1 h2
  have htl : t-l ≤ Real.pi := by
    by_contra! bad
    have pos : 0 < Real.sin (l-t) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith [mul_pos pc pos]
  by_contra! bad
  have neg := Real.sin_neg_of_neg_of_neg_pi_lt (show r-t < 0 by linarith) (by linarith)
  linarith [mul_neg_of_pos_of_neg pc neg]

/-- A transition on a *specified* arc. Equal lifts require forward order.
The opposite arc can use r = l + 2π. Seam endpoints are allowed. -/
theorem ordered_transition {a b : ℂ} {mid tail : List ℂ} {l r : ℝ}
    (ho : OrientedBoundary (a :: (mid ++ b::tail)))
    (ha : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} (cis l) a)
    (hb : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} (cis r) b)
    (ord : l < r ∨ (l = r ∧ dot (Complex.I*cis l) a < dot (Complex.I*cis l) b))
    (seen : ℂ → Bool) (sa : seen a = false) (sb : seen b = true) :
    let S := {z | z ∈ a :: (mid ++ b::tail)}
    ∃ pre x y post, a :: (mid ++ [b]) = pre ++ x :: y :: post ∧
      seen x = false ∧ seen y = true ∧
      ∃ t ∈ Icc l r, SupportsOn S (cis t) x ∧ SupportsOn S (cis t) y := by
  rcases ord with lt|⟨rfl,forward⟩
  · let S := {z | z ∈ a :: (mid ++ b::tail)}
    obtain ⟨pre,x,y,post,eq,sx,sy⟩ := exists_transition seen a b mid sa sb
    have ne : x ≠ y := by intro e; rw [e,sy] at sx; contradiction
    have listEq : a :: (mid ++ b::tail) = pre ++ x :: y :: (post ++ tail) := by
      simpa using congrArg (fun zs => zs ++ tail) eq
    have orient : OrientedBoundary (pre ++ x :: y :: (post ++ tail)) := listEq ▸ ho
    obtain ⟨t,ht,hx,hy,c,pc,e⟩ := normal_edge orient ne l
    have sx' : SupportsOn S (cis t) x := by unfold S; rw [listEq]; exact hx
    have sy' : SupportsOn S (cis t) y := by unfold S; rw [listEq]; exact hy
    refine ⟨pre,x,y,post,eq,sx,sy,t,⟨ht.1,?_⟩,sx',sy'⟩
    by_contra! bad
    have only (z : ℂ) (hz : z ∈ a :: (mid ++ [b])) (sz : SupportsOn S (cis t) z) :
        z = a ∨ z = b := by
      by_contra! h
      have zm : z ∈ mid := by simpa [h.1,h.2] using hz
      have st : 0 < sideOfChord a z b := ho
        (((singleton_sublist.mpr zm).append (singleton_sublist.mpr (show b ∈ b::tail by simp))).cons₂ a)
      have inside : z ∈ S := by simp [S,zm]
      have opp := support_triple_side_nonneg (ha b (by simp)) (ha z inside)
        (hb a (by simp)) (hb z inside) (sz a (by simp [S])) (sz b (by simp [S]))
        (cis_triple_signs lt bad ht.2)
      rw [show sideOfChord a b z = -sideOfChord a z b by
        simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring] at opp
      linarith
    have xe := (only x (by rw [eq]; simp) sx').resolve_right
      (fun h => by rw [h,sb] at sx; contradiction)
    have ye := (only y (by rw [eq]; simp) sy').resolve_left
      (fun h => by rw [h,sa] at sy; contradiction)
    rw [xe,ye] at e
    exact not_le_of_gt bad (direct_window lt ht.2 pc e (ha b (by simp)) (hb a (by simp)))
  · obtain rfl := forward_face_arc ho ha hb forward
    exact ⟨[],a,b,[],rfl,sa,sb,l,⟨le_rfl,le_rfl⟩,ha,hb⟩

/-- Canonical lift for distinct witnesses having a common direction.
The reverse tangential order traverses a complete turn. -/
theorem same_angle_transition {a b : ℂ} {mid tail : List ℂ} {l : ℝ}
    (ho : OrientedBoundary (a :: (mid ++ b::tail)))
    (ha : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} (cis l) a)
    (hb : SupportsOn {z | z ∈ a :: (mid ++ b::tail)} (cis l) b)
    (seen : ℂ → Bool) (sa : seen a = false) (sb : seen b = true) :
    let S := {z | z ∈ a :: (mid ++ b::tail)}
    let r := if dot (Complex.I*cis l) a < dot (Complex.I*cis l) b then l else l+2*Real.pi
    cis r = cis l ∧
    ∃ pre x y post, a :: (mid ++ [b]) = pre ++ x :: y :: post ∧
      seen x = false ∧ seen y = true ∧
      ∃ t ∈ Icc l r, SupportsOn S (cis t) x ∧ SupportsOn S (cis t) y := by
  dsimp only
  split
  · rename_i h
    exact ⟨rfl,ordered_transition ho ha hb (.inr ⟨rfl,h⟩) seen sa sb⟩
  · have e := cis_periodic l
    exact ⟨e,ordered_transition ho ha (r := l+2*Real.pi) (by rw [e]; exact hb)
      (.inl (by linarith [Real.pi_pos])) seen sa sb⟩

end Bellman.Geometry
