/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Anchors.cor_1_11_of_dGamma

/-!
# Corollary 1.11, conditional (R3, R7)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Corollary 1.11** (paper.txt:L523-L527; tex:L524-L527; R3: conditional on `d_{√(8/3)} = 4`, and stated for
those complementary components of the closed ball whose boundary has quantum dimension at most `2`). -/
theorem cor_1_11_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ w : ℂ, w ∈ {u | s < (D (h ω)).1 (z, u)} →
      dimQ (D (h ω)) (frontier (connectedComponentIn {u | s < (D (h ω)).1 (z, u)} w)) ≤ 2 →
      dimH (frontier (connectedComponentIn {u | s < (D (h ω)).1 (z, u)} w)) ≤
        ENNReal.ofReal ((3 + 2 * Real.sqrt 2) / 3) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.cor_1_11_of_dGamma hd hD P hh z hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
