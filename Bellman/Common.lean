import Bellman.Geometry.InitialScan
import Bellman.Triangle.Origin
import Bellman.Certification.FiniteWindows
import Bellman.Geometry.Bridges
import Bellman.Triangle.ArcCandidate
import Bellman.Triangle.ArcWindow
import Bellman.Triangle.AtomicMesh
import Bellman.Triangle.DiscreteWork
import Bellman.Analysis.CircleBound
import Bellman.Analysis.CompactDistance
import Bellman.Analysis.CompactHull
import Bellman.Analysis.MatchedNormals
import Bellman.Analysis.OrderedOptimal
import Bellman.Analysis.StrictPartitions
import Bellman.Analysis.TimedPolygon
import Bellman.Calibration.SplitAtom
import Bellman.Certification.ArcCases
import Bellman.Geometry.DegenerateCurve
import Bellman.Geometry.FirstArrival
import Bellman.Geometry.HorizontalChains
import Bellman.Geometry.NormalCone
import Bellman.Geometry.OrderedTransition
import Bellman.Geometry.SupportFrame
import Bellman.Triangle.AngularGrid
import Bellman.Triangle.AngularRepresentatives
import Bellman.Triangle.CircleAllocation
import Bellman.Triangle.CutApprox
import Bellman.Triangle.Directed
import Bellman.Triangle.GapEnvelope
import Bellman.Triangle.TimeMeasure
import Bellman.Calibration.AtomicIntegral
import Bellman.Triangle.FixedMask
import Bellman.Analysis.Absolute
import Bellman.Triangle.MeshTotal
import Bellman.Triangle.AdjacentFace
import Bellman.Triangle.CircleCuts
import Bellman.Analysis.ExactLength
import Bellman.Calibration.MaskCode
import Bellman.Calibration.CutEnvelope
import Bellman.Triangle.ProfileCertificate
import Bellman.Triangle.MarkProjection
import Bellman.Triangle.ProtectedCertificate
import Bellman.Triangle.WindowTail
import Bellman.Triangle.GridLimit
import Bellman.Triangle.TraceMask
import Bellman.Triangle.Pushforward
import Bellman.Calibration.Independent
import Bellman.Geometry.ChainTimes
import Bellman.Calibration.GapCuts
import Bellman.Calibration.DiscreteSharp
import Bellman.Triangle.ProtectedFinite
import Bellman.Triangle.AtomTail
import Bellman.Triangle.SourceChord
import Bellman.Triangle.ContactPlan
import Bellman.Triangle.GridExistence
import Bellman.Certification.WeightedBox
import Bellman.Triangle.GridCertificate
import Bellman.Triangle.ForestSimilarity
import Bellman.Certification.MixedEscape
import Bellman.Certification.Stationary
import Bellman.Triangle.JointEquality
import Bellman.Analysis.Inscribed
import Bellman.Triangle.PlacedArc
import Bellman.Triangle.Coherent
import Bellman.Geometry.Interleave
import Bellman.Geometry.FaceSplit
import Bellman.Calibration.WeightStates
import Bellman.Calibration.OrderedCuts
import Bellman.Triangle.FirstContact
import Bellman.Triangle.RescaleGrid
import Bellman.Triangle.ContactLength
import Bellman.Triangle.ArcWork
import Bellman.Calibration.FTC
import Bellman.Triangle.Speed
import Bellman.Triangle.Adaptive
import Bellman.Triangle.Grid
import Bellman.Triangle.Simultaneous
import Bellman.Analysis.Polygon
import Bellman.Triangle.Existence
import Bellman.Triangle.Contour
import Bellman.Triangle.Atomic
import Bellman.Triangle.Mesh
import Bellman.Triangle.Sagitta
import Bellman.Certification.Finite
import Bellman.Certification.Phases
import Bellman.Geometry.Traversal
import Bellman.Geometry.Counting
import Bellman.Geometry.Markers
import Bellman.Geometry.WeakAngles
import Bellman.Geometry.Refinement
import Bellman.Geometry.Contacts
import Bellman.Geometry.Transitions
import Bellman.Geometry.EdgeBlocks

open Set Bellman.SO2
namespace Bellman.General.Forest

/-- A–E for arbitrary positively ordered triangles, original continuous
competitors and one common direction measure per shortest vertex traversal. -/
theorem unified (T : Forest) :
    (∀ γ : Curve, T.escapes (range γ) ↔ T.R ≤ T.m (convexHull ℝ (range γ))) ∧
    (0 < T.D ∧ T.E = T.R/T.D ∧
      ∃ γ : Curve, Rectifiable γ ∧ T.escapes (range γ) ∧ (length γ).toReal = T.E) ∧
    (∀ η : Curve, Rectifiable η → 0 < T.m (range η) →
      T.E ≤ T.R*(length η).toReal/T.m (range η)) ∧
    (∀ M : ℝ, 0 ≤ M → T.CalibrationAt M → T.R*M ≤ T.E) ∧
    (∀ M : ℝ, 0 ≤ M → T.CalibrationAt M → ∀ η : Curve, Rectifiable η →
      0 < T.m (range η) →
      (T.R*M ≤ T.E ∧ T.E ≤ T.R*(length η).toReal/T.m (range η)) ∧
      (M = (length η).toReal/T.m (range η) →
        let γ := scale (T.R/T.m (range η)) η
        T.E = T.R*M ∧ Rectifiable γ ∧ T.escapes (range γ) ∧
        (length γ).toReal = T.E ∧
        ∀ ξ : Curve, Rectifiable ξ → T.escapes (range ξ) → length γ ≤ length ξ)) :=
  ⟨T.escape_curve,T.existence,T.upper,fun _ => T.dual,fun _ => T.global_optimality⟩

end Bellman.General.Forest
