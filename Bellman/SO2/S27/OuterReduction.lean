import Bellman.SO2.S27.MeshWindows
import Bellman.SO2.S27.LowGlobalReduction
import Bellman.SO2.S27.MeshGeometry
import Bellman.SO2.S27.MiddleCuts
import Bellman.SO2.S27.EndpointGlobal

namespace Bellman.SO2.S27
open Set
open S28 (splitMass selectMass)

/-- The only force obligation remaining for the ordered part of the low
parameter interval. It consists of the cuts outside the F–M window. -/
def OrderedOuterBound (z : Icc (1/4 : ℝ) S28.e27) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ),
    MeshWindows v arc → ∀ (n : ℂ), ‖n‖ = 1 → ∀ cut : ℕ,
    (cut < v 24 ∨ v 12 ≤ cut) →
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ cut),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1

private theorem cornerMass_nonneg (z : Icc (1/4 : ℝ) S28.e27) :
    0 ≤ cornerMass z (branchAngles z).1 := by
  obtain ⟨hθ,hθl,hl,_,_⟩ := branch_angle_constraints z
  unfold cornerMass delta
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith only [hθl]) (by linarith only [hθ,hl,Real.pi_pos]))

private theorem transferMass_bounds (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (f : ℕ) (arc : ArcSource k → ℕ) :
    let p := entryAngle z (branchAngles z).1
    let q := (branchAngles z).2
    0 ≤ transferMass z p q f arc ∧ transferMass z p q f arc ≤ legA z*(q-p) := by
  intro p q
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hθ := S28.theta_mem hz
  have h₁ := (branch_angle_constraints z).2.1
  have hpq : p ≤ q := (arc_angle_order z).1
  have hq := (arc_angle_order z).2
  have hw : q-p ≤ Real.pi/2 := by unfold p entryAngle q; unfold S28.theta at hθ; linarith only [h₁,hθ.2,hq]
  have hmass := meshWeight_nonneg hpq hw k
  unfold transferMass
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => ?_),?_⟩
  · unfold selectMass
    split <;> simp [hmass]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ _ : Fin (k+1), meshWeight p q k := by
      apply Finset.sum_le_sum
      intro i _
      unfold selectMass
      split <;> simp [hmass]
    _ ≤ q-p := by simpa using meshWeight_total_le hpq k

/-- The outer force obligation for a fixed actual chronology needs only
the core anchor inequalities. Extra visit-order restrictions can be used
in the force proof when they are available. -/
def MeshOuterBoundAt (z : Icc (1/4 : ℝ) S28.e27) (v : Fin 25 → ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ arc : ArcSource k → ℕ,
    MeshCoreWindows v arc → ∀ n : ℂ, ‖n‖ = 1 → ∀ cut : ℕ,
    (cut < v 24 ∨ v 12 ≤ cut) →
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ cut),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1

def SupportedOuterBoundAt (z : Icc (1/4 : ℝ) S28.e27) {xs : List ℂ}
    (A : S28.Anchors xs) (v : Fin 25 → ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ points : ArcSource k → ℂ,
    (∀ u, points u ∈ xs) →
    (∀ (σ : Fin 2) (i : Fin (k+1)) (a : Fin 3),
      let n := forestDirection z (meshNormal (entryAngle z (branchAngles z).1)
        (branchAngles z).2 (cis A.angle) σ i) a
      dot n (points (σ,i,a)) = support {x | x ∈ xs} n) →
    let arc := fun u => xs.idxOf (points u)
    MeshCoreWindows v arc → ∀ cut : ℕ, (cut < v 24 ∨ v 12 ≤ cut) →
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ cut),
      mixedLoad z l p q (cis A.angle) (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1

/-- Pass from the force bounds to the sharp lower bound along the actual
shortest extreme traversal, with no required order between J and T,p,q. -/
theorem geometric_lower_of_supported_outer (z : Icc (1/4 : ℝ) S28.e27) (hleft : (1/4:ℝ) < z)
    {xs : List ℂ} (A : S28.Anchors xs) (pt : Fin 25 → ℂ) {order : List (Fin 25)} {m : ℝ}
    (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n)
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hcy : CyclicEndRemoval (List.finRange 25) order) (hmem : ∀ i, pt i ∈ xs)
    (hF : pt 24 = xs.get A.first) (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (ht : order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)))
    (hcore : let v := fun i => xs.idxOf (pt i);
      v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8)
    (hOuter : SupportedOuterBoundAt z A (fun i => xs.idxOf (pt i))) :
    candidateMass z*m ≤ chainLength xs := by
  classical
  let l := (branchAngles z).1
  let p := entryAngle z l
  let q := (branchAngles z).2
  let ν := cornerMass z l
  let c := splitMass q
  let L := baseMass z l q
  let n := cis A.angle
  let v (i : Fin 25) := xs.idxOf (pt i)
  let x (i : ℕ) := xs.getD i 0
  let N := xs.length-1
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hpq : p < q := strict_branch_arc z hleft
  have hθ := S28.theta_mem hz
  have h₁ := (branch_angle_constraints z).2.1
  have hq := (arc_angle_order z).2
  have hw : q-p ≤ Real.pi/2 := by unfold p entryAngle q; unfold S28.theta at hθ; linarith only [h₁,hθ.2,hq]
  have hν : 0 ≤ ν := cornerMass_nonneg z
  have hvF : v 24 = A.first.val := by unfold v; rw [hF,List.get_eq_getElem,List.idxOf_getElem hn]
  have hvM : v 12 = A.middle.val := by unfold v; rw [hM,List.get_eq_getElem,List.idxOf_getElem hn]
  have hvT : v 0 = A.last.val := by unfold v; rw [hT,List.get_eq_getElem,List.idxOf_getElem hn]
  have hFM : v 24 < v 12 := by rw [hvF,hvM]; exact A.first_lt_middle
  have hMT : v 12 < v 0 := by rw [hvM,hvT]; exact A.middle_lt_last
  have hc (c : Corner) := corner_barrier c hcy v ht hFM hMT hcore
  have hcorner : v 21 ≤ v 24 ∧ v 17 ≤ v 24 ∧ v 12 ≤ v 9 ∧ v 12 ≤ v 5 :=
    ⟨hc .H,hc .U,hc .J,hc .W⟩
  have hlen : 0 < xs.length := (Nat.zero_le _).trans_lt A.first.isLt
  have hxs : xs = (List.range (N+1)).map x := by
    apply List.ext_getElem
    · simp [N]; omega
    · intro i hi hj
      simp only [x,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,Option.getD_some]
  have hget (y : ℂ) (hy : y ∈ xs) : x (xs.idxOf y) = y := by
    have hlen := List.idxOf_lt_length hy
    simp only [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some,List.getElem_idxOf hlen]
  obtain ⟨k₀,hk₀⟩ := hOuter
  conv_rhs => rw [hxs,chainLength_range_map]
  apply lower_of_mixed_mesh z ⟨hz.1.le,hz.2.le⟩ (norm_cis _) x N hfloor pt hpt hpq hw hν k₀
  intro k hk
  obtain ⟨points,hpoints,harcContact,hslots⟩ := exists_chronological_arc_mesh z hleft A hn he hmin
    hpt hmem hF hM hT hcore k
  let arc (a : ArcSource k) := xs.idxOf (points a)
  let τ := transferMass z p q (v 24) arc
  let w₁ := L-c+legA z*ν+τ
  let w₂ := c-legA z*ν-τ
  have hS : ∀ σ i j, (S28.meshSlot σ j).barrier (v 24) (v 12) (arc (σ,i,j)) := by
    simpa only [hvF,hvM,arc] using hslots
  have hW : MeshCoreWindows v arc := ⟨hFM,hMT,hcore,hcorner,hS⟩
  have hτ : 0 ≤ τ ∧ τ ≤ legA z*(q-p) := transferMass_bounds z (v 24) arc
  have hmargin := TransferRows.transfer_margins z
  have hv₁ : 0 ≤ w₁ := by
    have haν : 0 ≤ legA z*ν := mul_nonneg (Real.sqrt_nonneg _) hν
    have h := hmargin.2.1
    change 0 < L-c at h
    unfold w₁; linarith only [h,hτ.1,haν]
  have hv₂ : 0 ≤ w₂ := by
    have h := hmargin.2.2
    change legA z*ν+legA z*(q-p) < c at h
    unfold w₂; linarith only [h,hτ.2]
  refine ⟨meshVisit v arc,w₁,w₂,c,hv₁,hv₂,by unfold w₁ w₂; ring,?_,?_,?_,?_⟩
  · intro i
    have hlt : meshVisit v arc i < xs.length := by
      cases i with
      | inl a => exact List.idxOf_lt_length (hmem (sourceLabel a))
      | inr a => exact List.idxOf_lt_length (hpoints a)
    dsimp only [N]; omega
  · intro i; exact hget _ (hmem (sourceLabel i))
  · intro σ i j
    change dot _ (x (xs.idxOf (points (σ,i,j)))) = _
    rw [hget _ (hpoints _)]; exact harcContact σ i j
  · intro cut _
    by_cases hcut : v 24 ≤ cut ∧ cut < v 12
    · exact middle_mixed_cut_le z v arc cut (norm_cis _) hcut.1 hcut.2 hMT.le hcore hcorner hS
    · have hside : cut < v 24 ∨ v 12 ≤ cut := by
        by_cases hf : cut < v 24
        · exact Or.inl hf
        exact Or.inr (Nat.le_of_not_lt fun hm => hcut ⟨Nat.le_of_not_lt hf,hm⟩)
      exact hk₀ k hk points hpoints harcContact hW cut hside

theorem geometric_lower_of_outer (z : Icc (1/4 : ℝ) S28.e27) (hleft : (1/4:ℝ) < z)
    {xs : List ℂ} (A : S28.Anchors xs) (pt : Fin 25 → ℂ) {order : List (Fin 25)} {m : ℝ}
    (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n)
    (hpt : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt)
    (hcy : CyclicEndRemoval (List.finRange 25) order) (hmem : ∀ i, pt i ∈ xs)
    (hF : pt 24 = xs.get A.first) (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (ht : order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)))
    (hcore : let v := fun i => xs.idxOf (pt i);
      v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8)
    (hOuter : MeshOuterBoundAt z (fun i => xs.idxOf (pt i))) :
    candidateMass z*m ≤ chainLength xs := by
  apply geometric_lower_of_supported_outer z hleft A pt hn he hmin hm hfloor hpt hcy hmem hF hM hT ht hcore
  obtain ⟨k₀,hk⟩ := hOuter
  exact ⟨k₀,fun k h points _ _ hw j hj => hk k h _ hw _ (norm_cis _) j hj⟩

/-- Apply the geometric force theorem to the low ordered class. -/
theorem low_continuous_of_outer (z : Icc (1/4 : ℝ) S28.e27) (hleft : (1/4:ℝ) < z)
    (hOuter : OrderedOuterBound z) : LowContinuousBound z := by
  intro xs A pt order d m hn he hmin hm hfloor hpt hcy hmem hF hM hT ht hr hd
  let v (i : Fin 25) := xs.idxOf (pt i)
  obtain ⟨hcore,hJ⟩ := LowOrderCover.ordered_times hcy hr hd v ht
  refine geometric_lower_of_outer z hleft A pt hn he hmin hm hfloor hpt hcy hmem hF hM hT ht hcore ?_
  obtain ⟨k₀,hk₀⟩ := hOuter
  exact ⟨k₀,fun k hk arc h n hn cut hcut => hk₀ k hk v arc ⟨h,hJ⟩ n hn cut hcut⟩

/-- The low open-interval proof now reduces to the outer time windows. -/
theorem low_exact_of_outer (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hz : (z:ℝ) ≤ 51/200) (hOuter : OrderedOuterBound z) :
    optimum z = length (candidate z) :=
  low_exact_of_continuous z hleft hz (low_continuous_of_outer z hleft hOuter)


/-- The 30-degree point already has its own kernel-checked certificate,
so the outer-window hypothesis is needed only above it. -/
theorem low_closed_exact_of_outer (z : Icc (1/4 : ℝ) S28.e27)
    (hz : (z:ℝ) ≤ 51/200) (hOuter : (1/4:ℝ) < z → OrderedOuterBound z) :
    optimum z = length (candidate z) := by
  rcases eq_or_lt_of_le z.2.1 with hl | hl
  · rw [exact_at_left z hl.symm,candidate_length_at_left z hl.symm]
  · exact low_exact_of_outer z hl hz (hOuter hl)

end Bellman.SO2.S27
