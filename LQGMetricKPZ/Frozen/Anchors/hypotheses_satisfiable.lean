/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Internal.Anchors.hypotheses_satisfiable

/-!
# Non-vacuity of the anchor hypotheses
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- Non-vacuity (not a source result): for every `γ ∈ (0,2)` the hypotheses of the anchors are jointly
satisfiable (paper.txt:L284-L285). -/
theorem hypotheses_satisfiable (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistC), IsGFFPlusCont h P ∧ ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.hypotheses_satisfiable γ hγ0 hγ2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
