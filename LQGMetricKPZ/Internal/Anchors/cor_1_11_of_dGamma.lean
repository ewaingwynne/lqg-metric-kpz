/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Cor.Main

/-!
# Provider for `LQGMetricKPZ.cor_1_11_of_dGamma`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/cor_1_11_of_dGamma.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.cor_1_11_of_dGamma`. -/
theorem cor_1_11_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ w : ℂ, w ∈ {u | s < (D (h ω)).1 (z, u)} →
      dimQ (D (h ω)) (frontier (connectedComponentIn {u | s < (D (h ω)).1 (z, u)} w)) ≤ 2 →
      dimH (frontier (connectedComponentIn {u | s < (D (h ω)).1 (z, u)} w)) ≤
        ENNReal.ofReal ((3 + 2 * Real.sqrt 2) / 3) := by
  filter_upwards [Cor.cor_1_11_core hd hD P hh] with ω hω w _ hq
  exact hω _ isClosed_frontier.measurableSet hq

end LQGMetricKPZ.Internal

end
