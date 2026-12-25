import Mathlib.Topology.ContinuousMap.Compact
import Bellman.Triangle.Escape
import Bellman.SO2.ExtremeTraversal
open Set Bellman.SO2
noncomputable section
namespace Bellman.General

def nodes (xs : List ℂ) := {p | p ∈ xs}
def full (S : Set ℂ) := ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det (b-a) (c-a) ≠ 0
def shortest (xs : List ℂ) := xs.Nodup ∧
  nodes xs = (convexHull ℝ (nodes xs)).extremePoints ℝ ∧
  ∀ ys : List ℂ, ys.Perm xs → chainLength xs ≤ chainLength ys

theorem compact_nodes (xs : List ℂ) : IsCompact (nodes xs) := (List.finite_toSet _).isCompact

theorem inflate (xs : List ℂ) (hx : xs ≠ []) {δ : ℝ} (hd : 0 < δ) :
    ∃ ys, nodes xs ⊆ nodes ys ∧ full (convexHull ℝ (nodes ys)) ∧
      chainLength ys ≤ chainLength xs + 4*δ := by
  cases xs with
  | nil => contradiction
  | cons a tail =>
    let x : ℂ := ⟨δ,0⟩
    let y : ℂ := ⟨0,δ⟩
    let ys := (a+x)::a::(a+y)::a::tail
    refine ⟨ys,?_,?_,?_⟩
    · intro p hp
      simp [nodes,ys] at hp ⊢
      tauto
    · refine ⟨a,subset_convexHull ℝ _ (by simp [ys,nodes]),a+x,
        subset_convexHull ℝ _ (by simp [ys,nodes]),a+y,
        subset_convexHull ℝ _ (by simp [ys,nodes]),?_⟩
      simp [det,x,y,hd.ne']
    · have ex : ‖x‖ = δ := by
        change ‖(δ : ℂ)‖ = δ
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
      have ey : ‖y‖ = δ := by simpa [x,y,J] using (norm_J x).trans ex
      change ‖a-(a+x)‖ + (‖a+y-a‖ + (‖a-(a+y)‖ + chainLength (a::tail))) ≤ _
      simp only [add_sub_cancel_left,sub_add_cancel_left,norm_neg,ex,ey]
      linarith

namespace Forest
variable (T : Forest)
def perimeter := ‖T.u‖ + ‖T.v‖ + ‖T.w‖
theorem per_nonneg : 0 ≤ T.perimeter := by unfold perimeter; positivity

theorem near {S L : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    (k : IsCompact L) (f : L.Nonempty) {δ : ℝ}
    (a : ∀ p ∈ S, ∃ q ∈ L, dist p q ≤ δ) :
    T.m S ≤ T.m L + T.perimeter*δ := by
  obtain ⟨q,hq,eq,_⟩ := T.minimum k f
  have b (x : ℂ) := support_le_of_near e k a (q*x)
  simp only [norm_mul,hq,one_mul] at b
  have d := ((T.le_m h e _).mp le_rfl) q hq
  rw [← eq]
  unfold phi at *
  unfold perimeter
  linarith only [d,b T.u,b T.v,b T.w]

theorem continuous_score : Continuous (fun γ : Curve => T.m (range γ)) := by
  suffices LipschitzWith ⟨T.perimeter,T.per_nonneg⟩ (fun γ : Curve => T.m (range γ))
    from this.continuous
  have b (γ η : Curve) :
      T.m (range γ) ≤ T.m (range η) + T.perimeter * dist γ η := by
    apply T.near (isCompact_range γ.continuous) (range_nonempty _)
      (isCompact_range η.continuous) (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    exact ⟨η t,mem_range_self _,ContinuousMap.dist_apply_le_dist t⟩
  apply LipschitzWith.of_dist_le_mul
  intro γ η
  rw [Real.dist_eq]
  change |T.m (range γ) - T.m (range η)| ≤ T.perimeter * dist γ η
  have d := b η γ
  rw [dist_comm] at d
  exact abs_sub_le_iff.mpr ⟨by linarith [b γ η],by linarith⟩

theorem reduce {M : ℝ}
    (low : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
      M*T.m (nodes xs) ≤ chainLength xs)
    (xs : List ℂ) (hx : full (convexHull ℝ (nodes xs))) :
    M*T.m (nodes xs) ≤ chainLength xs := by
  obtain ⟨ys,hnd,he,hh,hl,hmin⟩ := exists_shortest_extreme_traversal xs
  change convexHull ℝ (nodes ys) = convexHull ℝ (nodes xs) at hh
  have fy : full (convexHull ℝ (nodes ys)) := hh.symm ▸ hx
  have ne (zs : List ℂ) (hz : full (convexHull ℝ (nodes zs))) : (nodes zs).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨p,hp,_⟩ := hz
    simp [h] at hp
  have sy : shortest ys := ⟨hnd,by rw [hh]; exact he,hmin⟩
  rw [← T.hull (compact_nodes xs) (ne xs hx),← hh,T.hull (compact_nodes ys) (ne ys fy)]
  exact (low ys fy sy).trans hl

theorem all_curves {M : ℝ} (hm : 0 ≤ M)
    (low : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
      M*T.m (nodes xs) ≤ chainLength xs)
    (γ : Curve) (hγ : Rectifiable γ) :
    M*T.m (range γ) ≤ (length γ).toReal := by
  by_contra! bad
  let d := M*T.m (range γ) - (length γ).toReal
  have hd : 0 < d := sub_pos.mpr bad
  let C := 4 + M*T.perimeter
  have hc : 0 < C := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hm T.per_nonneg)
  let δ := d/(2*C)
  have hδ : 0 < δ := div_pos hd (by positivity)
  obtain ⟨xs,hx,hL,hp⟩ := exists_polygon_near_curve γ hγ hδ
  obtain ⟨ys,sub,fy,ly⟩ := inflate xs hx hδ
  have a : ∀ p ∈ range γ, ∃ q ∈ nodes ys, dist p q ≤ δ := by
    intro p h
    obtain ⟨q,b,c⟩ := hp p h
    exact ⟨q,sub b,c.le⟩
  obtain ⟨_,hb,_⟩ := a (γ 0) (mem_range_self _)
  have b := T.near (isCompact_range γ.continuous) (range_nonempty _)
    (compact_nodes ys) ⟨_,hb⟩ a
  have eq : C*δ = d/2 := by dsimp [δ]; field_simp; ring
  unfold C d at eq
  linarith only [bad,eq,hL,ly,T.reduce low ys fy,mul_le_mul_of_nonneg_left b hm]

theorem lower {M : ℝ} (hm : 0 ≤ M)
    (low : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
      M*T.m (nodes xs) ≤ chainLength xs)
    (γ : Curve) (hγ : Rectifiable γ) (he : T.escapes (range γ)) :
    T.R*M ≤ (length γ).toReal := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((T.criterion (isCompact_range γ.continuous)
    (range_nonempty _)).mp he) hm).trans (T.all_curves hm low γ hγ)

end Forest
end Bellman.General
