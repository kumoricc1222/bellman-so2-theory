import Bellman.RightPilot.Arc23.PrefixData
import Bellman.RightPilot.Arc23.PrefixAngle
import Bellman.RightPilot.Arc23.Reverse
import Bellman.RightPilot.Arc23.Active

open Set Real Bellman.SO2
namespace Bellman.RightPilot.Arc23
open Arc24
noncomputable section

theorem event_slab : Prefix.event ∈ Events.slab := by
  exact ⟨by linarith only [Prefix.event_spec.1.1],by linarith only [Prefix.event_spec.1.2]⟩

local notation "z₀" => Prefix.event
local notation "x₀" => Joined.χ z₀
local notation "r₀" => Joined.r z₀
local notation "a₀" => legA z₀
local notation "b₀" => legB z₀

theorem identified :
    PrefixData.y z₀ x₀ r₀ = Reflection.ur a₀ b₀ ∧
    PrefixData.L z₀ x₀ r₀ = Reflection.lam a₀ b₀ ∧
    PrefixData.n z₀ x₀ = Reflection.nu a₀ b₀ ∧
    PrefixData.w z₀ x₀ r₀ = Reflection.w a₀ b₀ := by
  have h := Events.for_legs event_slab
  have hb : b₀^2 ≤ 1/2 := by linarith only [h.b2,Prefix.event_spec.1.2]
  obtain ⟨hx,hl,hn,hy,hp,hu,hw,_⟩ := PrefixData.at_event
  exact Reflection.reverse h.ha h.hb h.unit hb hl hn hx
    ((Reflection.unit_iff _).mpr hy) ((Reflection.unit_iff _).mpr hp)
    ((Reflection.unit_iff _).mpr hu) ((Reflection.unit_iff _).mpr hw) rfl rfl rfl

theorem event_eq : Arc24.Prefix.event = Events.right := by
  obtain ⟨hy,hl,hn,_⟩ := identified
  apply (Events.for_legs event_slab).root_of_angle (s := Joined.s z₀)
  · unfold Reflection.cs
    rw [← hl,← hn,← hy]
    exact (PrefixAngle.cos_eq Prefix.event_mem).symm
  · rw [← hy]
    simpa only [PrefixData.y,Arc25.u,cis_re,Real.cos_neg] using
      PrefixAngle.sin_eq Prefix.event_mem

/-- The *same* prefix event used by the global SO(2) solution, now with
a purely algebraic isolator. -/
theorem prefix_bracket : Prefix.event ∈
    Ioo (20726964769546/10^14 : ℝ) (20726964769547/10^14) := by
  rw [event_eq]
  exact Events.right_spec.1

theorem mu_vanishes : Reflection.mu a₀ b₀ = 0 :=
  ((Events.for_legs event_slab).mu_zero event_eq.le).mpr event_eq

/-- The S24 mass at the common contact, expressed using the reflected
weights and the same pair of arc directions. -/
theorem mass_at_event :
    Joined.mass z₀ = Reflection.lam a₀ b₀ + Reflection.nu a₀ b₀ +
      Reflection.mu a₀ b₀ + (r₀ - Joined.s z₀)/a₀ := by
  rw [mu_vanishes,add_zero,← identified.2.1,← identified.2.2.1]
  rfl

theorem active_range : Events.left < Prefix.event := by
  rw [event_eq]
  exact Events.left_lt_right

end
end Bellman.RightPilot.Arc23
