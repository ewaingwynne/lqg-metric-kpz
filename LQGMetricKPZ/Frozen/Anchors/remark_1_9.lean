/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Anchors.remark_1_9

/-!
# Remark 1.9, (1.16): Hölder dimension bounds
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Remark 1.9**, PDF (1.16) (paper.txt:L471-L480; tex:L487-L495; AUTO-4). -/
theorem remark_1_9 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH X / ENNReal.ofReal (xiGamma γ * (Q γ + 2)) ≤ dimQ (D (h ω)) X ∧
      dimQ (D (h ω)) X ≤ dimH X / ENNReal.ofReal (xiGamma γ * (Q γ - 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.remark_1_9 hγ0 hγ2 hD P hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
