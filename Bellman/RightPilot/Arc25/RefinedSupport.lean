import Bellman.RightPilot.Arc25.GeometryVisits
import Bellman.RightPilot.RefinedContacts

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- Each retained mark is a genuine contact of one of the refined forests.
The last label is the other end of the common supporting face. -/
theorem refined_mark_support_of_mem {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    {xs : List ℂ} (A : S28.Anchors xs) {pt : Fin 25 → ℂ}
    (hc : S27.AtomicContacts z (Refined.parameter z) S26.q0
      (cis A.angle) {x | x ∈ xs} pt)
    (hm : ∀ i, pt i ∈ xs) (hfirst : pt 24 = xs.get A.first)
    (hlast : pt 0 = xs.get A.last) :
    MarkSupport z A.angle xs (fun i => pt (Refined.atPos (keptIndex i))) := by
  classical
  have hcover : ∀ i : Fin 25, i ≠ 24 → ∃ f : Fin 10, ∃ j : Fin 3, S27.labelOf f j = i := by
    decide +kernel
  have hmax (i : Fin 25) (hi' : i ≠ 24) :
      SupportsOn {x | x ∈ xs}
        (cis (A.angle + S27.labelAngle (S28.theta z)
          (S27.entryAngle z (Refined.parameter z)) S26.q0 i)) (pt i) := by
    obtain ⟨f,j,hfj⟩ := hcover i hi'
    subst i
    have h := hc.1 f j
    rw [S27.direction_agrees_with_label hz, mul_comm, ← cis_add] at h
    intro y hy
    exact (dot_le_support (List.finite_toSet xs).isCompact hy _).trans_eq h.symm
  have hturn (i : Fin 25) :
      cis (A.angle + Refined.turn (S28.theta z) (Refined.rank i)) =
        cis (A.angle + S27.labelAngle (S28.theta z)
          (S27.entryAngle z (Refined.parameter z)) S26.q0 i) := by
    rw [Refined.parameter_eq, cis_add, cis_add, Refined.turn_label]
  have hs (i : Fin 25) (hi' : i ≠ 24) :
      SupportsOn {x | x ∈ xs}
        (cis (A.angle + Refined.turn (S28.theta z) (Refined.rank i))) (pt i) := by
    rw [hturn]
    exact hmax i hi'
  have hs24 : SupportsOn {x | x ∈ xs} (cis (A.angle + 2*Real.pi)) (pt 24) := by
    rw [cis_periodic]
    intro y hy
    have h0 := hs 0 (by decide)
    have hr : Refined.rank (0 : Fin 25) = 0 := rfl
    have ha : Refined.turn (S28.theta z) (0 : Fin 25) = 0 := rfl
    rw [hr,ha,add_zero] at h0
    have he := hc.2
    exact (h0 y hy).trans_eq he.symm
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨hm _,?_⟩
    have hi' : Refined.rank (Refined.atPos (keptIndex i)) = keptIndex i :=
      keptIndex_labels i
    have he : Refined.turn (S28.theta z) (Refined.rank (Refined.atPos (keptIndex i))) =
        markAngle z i := by rw [hi']; rfl
    by_cases h24 : Refined.atPos (keptIndex i) = 24
    · rw [h24] at he
      have hr : Refined.rank (24 : Fin 25) = 24 := rfl
      have ht : Refined.turn (S28.theta z) (24 : Fin 25) = 2*Real.pi := rfl
      rw [hr,ht] at he
      rw [h24,← he]
      exact hs24
    · rw [← he]
      exact hs _ h24
  · change dot (Complex.I * cis A.angle) (pt 24) <
      dot (Complex.I * cis A.angle) (pt 0)
    rw [hfirst,hlast]
    exact A.tangential_lt

theorem refined_mark_support {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    {xs : List ℂ} (A : S28.Anchors xs) {pt : Fin 25 → ℂ}
    (hc : S27.AtomicContacts z (Refined.parameter z) S26.q0
      (cis A.angle) {x | x ∈ xs} pt)
    (hm : ∀ i, pt i ∈ xs) (hfirst : pt 24 = xs.get A.first)
    (hlast : pt 0 = xs.get A.last) :
    MarkSupport z A.angle xs (fun i => pt (Refined.atPos (keptIndex i))) :=
  refined_mark_support_of_mem ⟨by linarith only [lo],by linarith only [hi]⟩ A hc hm hfirst hlast

end
end Bellman.RightPilot.Arc25.Gap

