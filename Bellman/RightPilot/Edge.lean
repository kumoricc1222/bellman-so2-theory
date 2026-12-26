import Bellman.RightPilot.MovingContacts
import Bellman.RightPilot.MovingOrder
import Bellman.RightPilot.Traversal

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The remaining template always has a correctly oriented moving edge,
including ties with the fixed contacts at either end of the angle interval. -/
theorem moving_edge {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) : MovingEdge z := by
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [zEvent_mem_slab.2]⟩
  have ht : S28.theta z ∈ Ioo 0 (Real.pi/4) :=
    ⟨(S28.theta_mem hz).1, by linarith only [theta_cap a b, Real.pi_gt_three]⟩
  intro ys A hn he hmin templ
  obtain ⟨pt, _, hc, hmem, _, hF, hM, hT, _, _, _, cuts⟩ := templ
  obtain ⟨σ,hs,c,s,hfc,hsf,eq,hmax,cross,hc0,hsθ⟩ :=
    Selection.select_template hz A hn he pt hc hmem hF hM hT cuts
  obtain ⟨p,hp,mem,shared,pc,ps,lo,hi⟩ := moving_contacts hz hc hmem
    (List.get_mem ys c) (List.get_mem ys s) hmax eq hc0 hsθ
  have pf : p 14 = ys.get A.first := (shared 14 24 rfl).trans hF
  have pl : p 0 = ys.get A.last := (shared 0 0 rfl).trans hT
  have sup (i : Fin 15) :
      SupportsOn {x | x ∈ ys} (aeDirection z σ (cis A.angle) i) (p i) := by
    intro x hx
    rw [hp.1 i]
    exact dot_le_support (List.finite_toSet ys).isCompact hx _
  obtain ⟨order,ho,time⟩ := moving_order hn he hmin p ht hs mem sup
    (by rw [pf,pl]; exact A.tangential_lt) (by rw [pc,ps]; exact cross) lo hi
  refine ⟨σ,p,order,hs,mem,hp,ho,time,?_,?_,fun i => ys.idxOf (pt i),?_,cuts⟩
  · rw [pf,pc,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact hfc
  · rw [pf,ps,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact hsf
  · intro i q e
    rw [shared i q e]

/-- Purely numerical remaining obligations for the whole slab. -/
theorem solve_of_weights {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (small_angle : ∀ σ ∈ Icc (0:ℝ) (1/100), ∃ w, ValidWeights z σ w)
    (large_angle : ∀ σ ∈ Icc (1/100:ℝ) (513/1000), ∃ w, ValidWeights z σ w) :
    Solves z (zPath z) (totalLength z) :=
  solve_of_edge_weights a b (moving_edge a b) small_angle large_angle

end Bellman.RightPilot
