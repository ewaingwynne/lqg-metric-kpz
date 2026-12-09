/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.Anchors.thm_1_8_euclid

/-!
# Theorem 1.8, (1.15): worst-case upper bound for the Euclidean dimension
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Theorem 1.8**, PDF (1.15) (paper.txt:L426-L440; tex:L437-L446): upper bound for the Euclidean dimension. -/
theorem thm_1_8_euclid {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      (dimQ (D (h ω)) X < ENNReal.ofReal (2 / (xiGamma γ * Q γ)) →
        dimH X ≤ ENNReal.ofReal (xiGamma γ * (dimQ (D (h ω)) X).toReal *
          (Q γ - xiGamma γ * (dimQ (D (h ω)) X).toReal + Real.sqrt (4
            - 2 * Q γ * xiGamma γ * (dimQ (D (h ω)) X).toReal
            + xiGamma γ ^ 2 * (dimQ (D (h ω)) X).toReal ^ 2)))) ∧
      (ENNReal.ofReal (2 / (xiGamma γ * Q γ)) ≤ dimQ (D (h ω)) X → dimH X ≤ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.thm_1_8_euclid hγ0 hγ2 hD P hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
