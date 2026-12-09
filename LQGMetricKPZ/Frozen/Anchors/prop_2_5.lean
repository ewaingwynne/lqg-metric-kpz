/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGMetricKPZ.Internal.Anchors.prop_2_5

/-!
# Proposition 2.5 (pathwise lower bound for thick points)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Proposition 2.5** (paper.txt:L851-L855, PDF (2.16); tex:L796-L803). -/
theorem prop_2_5 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α) / ENNReal.ofReal (xiGamma γ * (Q γ - α)) ≤
        dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.prop_2_5 hγ0 hγ2 hD P hh hH hα
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
