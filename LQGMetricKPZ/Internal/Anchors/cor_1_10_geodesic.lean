/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Internal.Cor.Main

/-!
# Provider for `LQGMetricKPZ.cor_1_10_geodesic`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/cor_1_10_geodesic.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.cor_1_10_geodesic`. -/
theorem cor_1_10_geodesic {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (η : ℝ → ℂ), a ≤ b → ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b) →
      (D (h ω)).len η a b = ENNReal.ofReal ((D (h ω)).1 (η a, η b)) →
      dimH (η '' Icc a b) ≤ ENNReal.ofReal (xiGamma γ * (Q γ - xiGamma γ +
        Real.sqrt (xiGamma γ ^ 2 - 2 * Q γ * xiGamma γ + 4))) := by
  filter_upwards [Cor.cor_1_10_core hγ0 hγ2 hD P hh] with ω hω a b η hab hc hg
  have := hω a b η hab hc (by rw [hg]; exact ENNReal.ofReal_ne_top)
  rwa [Cor.hfun_one] at this

end LQGMetricKPZ.Internal

end
