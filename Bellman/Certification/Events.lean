import Bellman.Certification.Angular
import Bellman.Triangle.Diameter
open Set Bellman.SO2 Filter Topology
noncomputable section
namespace Bellman.General

def Tie (S : Set ℂ) (n : ℂ) := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
  dot n x = support S n ∧ dot n y = support S n

theorem stable {S : Set ℂ} (h : S.Finite) (e : S.Nonempty)
    (q w : ℂ) (a : ¬Tie S (q*w)) :
    ∃ p ∈ S, ∀ᶠ r in 𝓝 q, support S (r*w) = dot (r*w) p := by
  obtain ⟨p,hp,eq⟩ := support_attained h.isCompact e (q*w)
  have l : ∀ᶠ r in 𝓝 q, ∀ y ∈ S, dot (r*w) y ≤ dot (r*w) p := by
    apply (eventually_all_finite h).mpr
    intro y hy
    by_cases b : p=y
    · subst y; exact Eventually.of_forall (fun _ => le_rfl)
    have s : dot (q*w) y < dot (q*w) p := by
      rw [eq]
      exact lt_of_le_of_ne (dot_le_support h.isCompact hy _) (fun eq' =>
        a ⟨p,hp,y,hy,b,eq,eq'⟩)
    have c (z : ℂ) : Continuous (fun r => dot (r*w) z) := by unfold dot; fun_prop
    exact (isOpen_lt (c y) (c p) |>.eventually_mem s).mono (fun _ hr => le_of_lt hr)
  refine ⟨p,hp,?_⟩
  filter_upwards [l] with r hr
  exact le_antisymm (support_le e hr) (dot_le_support h.isCompact hp _)

namespace Forest
variable (T : Forest)

theorem positive_pair {S : Set ℂ} (h : IsCompact S) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : 0 < T.m S := by
  have sub : ({x,y} : Set ℂ) ⊆ S := by
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl <;> assumption
  have e : ({x,y} : Set ℂ).Nonempty := ⟨x,by simp⟩
  have k : IsCompact ({x,y} : Set ℂ) := ((finite_singleton _).insert _).isCompact
  have a : 0 < T.m {x,y} := by
    rw [pair]; exact div_pos (mul_pos T.pos (dist_pos.mpr hne.symm)) T.diameter_pos
  refine a.trans_le ((T.le_m h ⟨x,hx⟩ _).mpr fun q hq =>
    ((T.le_m k e _).mp le_rfl q hq).trans ?_)
  exact add_le_add (add_le_add (support_mono e h sub _) (support_mono e h sub _))
    (support_mono e h sub _)

theorem event_minimum {S : Set ℂ} (h : S.Finite) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ T.phi S q = T.m S ∧
      (Tie S (q*T.u) ∨ Tie S (q*T.v) ∨ Tie S (q*T.w)) := by
  have e : S.Nonempty := ⟨x,hx⟩
  obtain ⟨q,hq,eq,b⟩ := T.minimum h.isCompact e
  refine ⟨q,hq,eq,?_⟩
  by_contra! nt
  obtain ⟨a,_,ha⟩ := stable h e q T.u nt.1
  obtain ⟨b',_,hb⟩ := stable h e q T.v nt.2.1
  obtain ⟨c,_,hc⟩ := stable h e q T.w nt.2.2
  have l : ∀ᶠ r in 𝓝 q, T.phi S r = T.witness a b' c r := by
    filter_upwards [ha,hb,hc] with r e₁ e₂ e₃
    unfold phi witness
    rw [e₁,e₂,e₃]
  have plus : Tendsto (fun t => q*cis t) (𝓝 0) (𝓝 q) := by
    simpa using ((continuous_const (y := q)).mul continuous_cis).tendsto 0
  have minus : Tendsto (fun t : ℝ => q*cis (-t)) (𝓝 0) (𝓝 q) := by
    simpa using plus.comp (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0 : ℝ)))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ((plus.eventually l).and (minus.eventually l))
  let t := min (δ/2) (Real.pi/2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht' : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have hπ : t ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  obtain ⟨ep,em⟩ := hd (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using ht')
  have wp := b (q*cis t) (by simp [norm_mul,hq])
  have wm := b (q*cis (-t)) (by simp [norm_mul,hq])
  rw [ep] at wp
  rw [em] at wm
  have id : T.witness a b' c (q*cis t) + T.witness a b' c (q*cis (-t)) =
      2 * Real.cos t * T.witness a b' c q := by
    simp only [witness,dot,Complex.mul_re,Complex.mul_im,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
    ring
  rw [← l.self_of_nhds,eq] at id
  have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ ht
  rw [Real.cos_zero] at lt
  linarith only [wp,wm,id,mul_lt_mul_of_pos_right lt (T.positive_pair h.isCompact hx hy hne)]

theorem event_criterion {S : Set ℂ} (h : S.Finite) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : T.escapes S ↔
    ∀ q : ℂ, ‖q‖ = 1 → (Tie S (q*T.u) ∨ Tie S (q*T.v) ∨ Tie S (q*T.w)) →
      T.R ≤ T.phi S q := by
  rw [criterion _ h.isCompact ⟨x,hx⟩]
  constructor
  · exact fun a q hq _ => (T.le_m h.isCompact ⟨x,hx⟩ _).mp a q hq
  · intro a
    obtain ⟨q,hq,eq,tie⟩ := T.event_minimum h hx hy hne
    rw [← eq]; exact a q hq tie
end Forest
end Bellman.General
