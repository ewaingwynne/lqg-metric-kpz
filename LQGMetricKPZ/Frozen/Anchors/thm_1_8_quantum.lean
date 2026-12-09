/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Anchors.thm_1_8_quantum

/-!
# Theorem 1.8, (1.14): worst-case upper bound for the quantum dimension
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Theorem 1.8**, PDF (1.14) (paper.txt:L405-L425; tex:L427-L436): upper bound for the quantum dimension. -/
theorem thm_1_8_quantum {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      (dimH X < ENNReal.ofReal (2 - γ ^ 2 / 2) →
        dimQ (D (h ω)) X ≤ ENNReal.ofReal ((dimH X).toReal /
          (xiGamma γ * (Q γ - Real.sqrt (4 - 2 * (dimH X).toReal))))) ∧
      (ENNReal.ofReal (2 - γ ^ 2 / 2) ≤ dimH X → dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.thm_1_8_quantum hγ0 hγ2 hD P hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
