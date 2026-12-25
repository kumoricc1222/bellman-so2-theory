import Mathlib.Data.Complex.FiniteDimensional
import Bellman.Triangle.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology

open Set
noncomputable section
namespace Bellman.Analysis

/-- The union includes the empty arity, so no base point in K is needed. -/
theorem compact_plane_hull {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (m : Fin 4) (p : (Fin m.val → K) × stdSimplex ℝ (Fin m.val)) : ℂ :=
    ∑ i, p.2.val i • (p.1 i).val
  have decomp : convexHull ℝ K = ⋃ m : Fin 4, range (f m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,hz,ind,hw,hs,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype ι := fi
      have bound := ind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Complex.finrank_real_complex] at bound
      let m : Fin 4 := ⟨Fintype.card ι, Nat.lt_succ_of_le bound⟩
      let e : Fin m.val ≃ ι := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨m, ⟨fun i => ⟨z (e i),hz (mem_range_self _)⟩,
        ⟨w ∘ e,fun i => (hw _).le,(e.sum_comp w).trans hs⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans hx
    · intro hx
      obtain ⟨m,⟨z,w⟩,rfl⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => w.property.1 i) w.property.2
        (fun i _ => subset_convexHull ℝ K (z i).property)
  rw [decomp]
  apply isCompact_iUnion
  intro m
  apply isCompact_range
  unfold f
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

end Bellman.Analysis

namespace Bellman.General

theorem balanced_span_iff (u v w : ℂ) (b : u + v + w = 0) :
    (∀ x : ℂ, ∃ a c d : ℝ, a • u + c • v + d • w = x) ↔ det u v ≠ 0 := by
  constructor
  · intro span h
    have hw : w = -(u+v) := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    obtain ⟨a,c,d,h₁⟩ := span 1
    obtain ⟨r,s,t,h₂⟩ := span Complex.I
    rw [hw] at h₁ h₂
    have q : det (a • u + c • v + d • -(u+v)) (r • u + s • v + t • -(u+v)) =
        ((a-d)*(s-t)-(c-d)*(r-t))*det u v := by
      simp [det,Complex.real_smul]; ring
    rw [h₁,h₂,h,mul_zero] at q
    norm_num [det] at q
  · intro h x
    refine ⟨det x v / det u v,det u x / det u v,0,?_⟩
    apply Complex.ext <;> simp [Complex.real_smul] <;> field_simp <;> unfold det <;> ring

end Bellman.General

