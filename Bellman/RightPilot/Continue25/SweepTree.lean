import Bellman.RightPilot.Continue25.SweepRows

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25

/-- Closed rational rectangles may share a face. A cut is valid even
when it creates an empty child, since only the parent needs covering. -/
inductive Partition where
  | leaf (i : Fin 90)
  | splitZ (x : ℚ) (l r : Partition)
  | splitS (x : ℚ) (l r : Partition)

namespace Partition

def check : Partition → ℚ → ℚ → ℚ → ℚ → Bool
  | leaf i, a, b, c, d =>
    decide ((rows i).Z.lo ≤ a ∧ b ≤ (rows i).Z.hi ∧
      (rows i).S.lo ≤ c ∧ d ≤ (rows i).S.hi)
  | splitZ x l r, a, b, c, d => l.check a x c d && r.check x b c d
  | splitS x l r, a, b, c, d => l.check a b c x && r.check a b x d

theorem sound {z σ : ℝ} (p : Partition) {a b c d : ℚ} (hp : p.check a b c d = true)
    (za : (a:ℝ) ≤ z) (zb : z ≤ (b:ℝ)) (sa : (c:ℝ) ≤ σ) (sb : σ ≤ (d:ℝ)) :
    ∃ i : Fin 90, (rows i).Z.Contains z ∧ (rows i).S.Contains σ := by
  induction p generalizing a b c d with
  | leaf i =>
    simp only [check,decide_eq_true_eq] at hp
    obtain ⟨ha,hb,hc,hd⟩ := hp
    refine ⟨i,⟨?_,?_⟩,?_,?_⟩
    · exact ((Rat.cast_le (K := ℝ)).mpr ha).trans za
    · exact zb.trans ((Rat.cast_le (K := ℝ)).mpr hb)
    · exact ((Rat.cast_le (K := ℝ)).mpr hc).trans sa
    · exact sb.trans ((Rat.cast_le (K := ℝ)).mpr hd)
  | splitZ x l r ih il =>
    simp only [check,Bool.and_eq_true] at hp
    rcases le_total z (x:ℝ) with h|h
    · exact ih hp.1 za h sa sb
    · exact il hp.2 h zb sa sb
  | splitS x l r ih il =>
    simp only [check,Bool.and_eq_true] at hp
    rcases le_total σ (x:ℝ) with h|h
    · exact ih hp.1 za zb sa h
    · exact il hp.2 za zb h sb

end Partition
end Bellman.RightPilot.Continue25
