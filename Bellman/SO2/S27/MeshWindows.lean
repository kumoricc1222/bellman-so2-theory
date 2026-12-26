import Bellman.SO2.S27.MeshCalibration
import Bellman.SO2.S28.MeshLower

namespace Bellman.SO2.S27

structure MeshCoreWindows {k : ℕ} (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) : Prop where
  first_lt_middle : v 24 < v 12
  middle_lt_last : v 12 < v 0
  old : v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8
  corner : v 21 ≤ v 24 ∧ v 17 ≤ v 24 ∧ v 12 ≤ v 9 ∧ v 12 ≤ v 5
  slots : ∀ σ i j, (S28.meshSlot σ j).barrier (v 24) (v 12) (arc (σ,i,j))

structure MeshWindows {k : ℕ} (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ)
    extends MeshCoreWindows v arc : Prop where
  joint : v 9 ≤ v 0 ∧ v 9 ≤ v 3 ∧ v 9 ≤ v 8

end Bellman.SO2.S27
