import Bellman.RightPilot.Continue25.SweepCheck0
import Bellman.RightPilot.Continue25.SweepCheck1
import Bellman.RightPilot.Continue25.SweepCheck2
import Bellman.RightPilot.Continue25.SweepCheck3
import Bellman.RightPilot.Continue25.SweepCheck4
import Bellman.RightPilot.Continue25.SweepCheck5
import Bellman.RightPilot.Continue25.SweepCheck6
import Bellman.RightPilot.Continue25.SweepCheck7
import Bellman.RightPilot.Continue25.SweepCheck8
import Bellman.RightPilot.Continue25.SweepPartition

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25

theorem all_good (i : Fin 90) : (rows i).Good := by
  by_cases h0 : i.val < 10
  ·
    have hlo : 0 ≤ i.val := by omega
    have he : (⟨0 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
    simpa only [he] using checked0 ⟨i.val % 10, by omega⟩
  ·
    by_cases h1 : i.val < 20
    ·
      have hlo : 10 ≤ i.val := by omega
      have he : (⟨10 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
      simpa only [he] using checked1 ⟨i.val % 10, by omega⟩
    ·
      by_cases h2 : i.val < 30
      ·
        have hlo : 20 ≤ i.val := by omega
        have he : (⟨20 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
        simpa only [he] using checked2 ⟨i.val % 10, by omega⟩
      ·
        by_cases h3 : i.val < 40
        ·
          have hlo : 30 ≤ i.val := by omega
          have he : (⟨30 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
          simpa only [he] using checked3 ⟨i.val % 10, by omega⟩
        ·
          by_cases h4 : i.val < 50
          ·
            have hlo : 40 ≤ i.val := by omega
            have he : (⟨40 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
            simpa only [he] using checked4 ⟨i.val % 10, by omega⟩
          ·
            by_cases h5 : i.val < 60
            ·
              have hlo : 50 ≤ i.val := by omega
              have he : (⟨50 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
              simpa only [he] using checked5 ⟨i.val % 10, by omega⟩
            ·
              by_cases h6 : i.val < 70
              ·
                have hlo : 60 ≤ i.val := by omega
                have he : (⟨60 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
                simpa only [he] using checked6 ⟨i.val % 10, by omega⟩
              ·
                by_cases h7 : i.val < 80
                ·
                  have hlo : 70 ≤ i.val := by omega
                  have he : (⟨70 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
                  simpa only [he] using checked7 ⟨i.val % 10, by omega⟩
                ·
                  have hlo : 80 ≤ i.val := by omega
                  have he : (⟨80 + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)
                  simpa only [he] using checked8 ⟨i.val % 10, by omega⟩

theorem sweep_valid {z σ M : ℝ} (za : 21/100 ≤ z) (zb : z ≤ 237/1000)
    (sa : 0 ≤ σ) (sb : σ ≤ 513/1000)
    (hm : ∀ i : Fin 90, (rows i).Z.Contains z → M ≤ (rows i).target) :
    ∃ i : Fin 90, Bellman.RightPilot.ValidFor z σ M (fun j => ((rows i).w j : ℝ)) := by
  obtain ⟨i, hz, hs⟩ := cover za zb sa sb
  exact ⟨i, (rows i).sound (all_good i) hz hs (hm i hz)⟩

end Bellman.RightPilot.Continue25
