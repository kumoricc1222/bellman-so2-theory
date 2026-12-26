import Mathlib.Data.Real.Pi.Bounds
import Bellman.SO2.S28.ProperCuts
import Bellman.SO2.S28.ProperForceChecks.All

/-! Full lower bound for the S28 interval, using the planar convex hull
reduction, the three clean cuts and the two checked families of proper cuts. -/
namespace Bellman.SO2.S28
open Set
open scoped ENNReal

private theorem exists_rowFits (z : Icc e27 S29.e28) (hstrict : (z : ℝ) < S29.e28) :
    ∃ r bs, RowFits r bs z (splitMass (branchAngles z).2)
      (forestMass z (branchAngles z).1 (branchAngles z).2) (branchAngles z).1 (branchAngles z).2 := by
  obtain ⟨r,hm,hz,hs,hp,hq⟩ := exists_checked_angle_box z
  have hc := List.all_eq_true.mp proper_force_checks r hm
  simp only [ProperRow.properForceCheck,Bool.and_eq_true_iff] at hc
  cases hbs : r.forceBoxes with
  | none => simp [hbs] at hc
  | some bs =>
    rw [hbs] at hc
    have hb := e27_e28_subset_parameterBand z.2
    have hθ := branch_theta_bounds hb
    have hgate := (branchAngles_spec z).1
    have hA : -Real.arcsin (legB z) ≤ (branchAngles z).1 := hgate.1
    have hB : (branchAngles z).2 < 0 := hgate.2.2
    have hpq : (branchAngles z).1 < (branchAngles z).2 :=
      lt_of_le_of_ne hgate.2.1 (fun h => hstrict.ne ((branch_right_event z).1 h))
    exact ⟨r,bs,⟨hb,r.forceBoxes_sound z hz hs hbs,hc.1.2,hc.2,hpq,
      by linarith only [hθ.2,hA,hB,Real.pi_pos],hp.1,hq.2⟩⟩

theorem mesh_prefix_bound (z : Icc e27 S29.e28) (hstrict : (z : ℝ) < S29.e28) :
    MeshPrefixBound z := by
  obtain ⟨r,bs,hrow⟩ := exists_rowFits z hstrict
  refine ⟨1440000, ?_⟩
  intro k hk f m visit φ hfm hF hM hT hP hQ hR hS ha cut
  let h : MeshBarriers f m visit := ⟨hfm,hF,hM,hT,hP,hQ,hR,hS,ha⟩
  have hh : (1440000 : ℝ) ≤ k := by exact_mod_cast hk
  have hfine : ((branchAngles z).2-(branchAngles z).1)/((k:ℝ)+1) ≤ 1/720000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hp := Real.pi_lt_four
    have hw := hrow.width
    linarith only [hh,hp,hw]
  by_cases hbefore : cut < f
  · by_cases he : visit (.inl 5) ≤ cut
    · by_cases hx : visit (.inl 6) ≤ cut
      · exact initial_prefix_norm_le z hrow.hpq visit h hbefore he hx (norm_cis _)
      · exact proper_initial_prefix_le z hrow visit h hbefore (Or.inr (lt_of_not_ge hx)) hfine (norm_cis _)
    · exact proper_initial_prefix_le z hrow visit h hbefore (Or.inl (lt_of_not_ge he)) hfine (norm_cis _)
  · by_cases hmiddle : cut < m
    · exact middle_prefix_norm_le z hrow.hpq visit h (le_of_not_gt hbefore) hmiddle (norm_cis _)
    · have hcut := le_of_not_gt hmiddle
      by_cases hx : cut < visit (.inl 4)
      · by_cases he : cut < visit (.inl 3)
        · by_cases ht : cut < visit (.inl 2)
          · exact terminal_suffix_norm_le z hrow.hpq visit h hcut ht he hx (norm_cis _)
          · exact proper_terminal_suffix_le z hrow visit h hcut (Or.inr (Or.inr (le_of_not_gt ht))) hfine (norm_cis _)
        · exact proper_terminal_suffix_le z hrow visit h hcut (Or.inr (Or.inl (le_of_not_gt he))) hfine (norm_cis _)
      · exact proper_terminal_suffix_le z hrow visit h hcut (Or.inl (le_of_not_gt hx)) hfine (norm_cis _)

theorem candidate_globally_optimal (z : Icc e27 S29.e28) :
    EscapesAt z (candidate z) ∧
      ∀ γ, Rectifiable γ → EscapesAt z γ → length (candidate z) ≤ length γ := by
  rcases eq_or_lt_of_le z.2.2 with h | h
  · refine ⟨candidate_escapes z,fun γ hr he => ?_⟩
    rw [candidate_attains_at_right h]
    exact sInf_le ⟨γ,he,hr,rfl⟩
  · exact candidate_optimal_of_mesh_prefix z (mesh_prefix_bound z h)

theorem exact_optimum (z : Icc e27 S29.e28) :
    optimum z = ENNReal.ofReal (atlasLength z (branchAngles z).1 (branchAngles z).2) := by
  rw [← length_candidate]
  rcases eq_or_lt_of_le z.2.2 with h | h
  · exact (candidate_attains_at_right h).symm
  · exact exact_of_mesh_prefix z (mesh_prefix_bound z h)

#print axioms Bellman.SO2.S28.proper_force_checks
#print axioms Bellman.SO2.S28.exact_optimum

end Bellman.SO2.S28
