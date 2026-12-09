/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Internal.Anchors.cor_1_10_geodesic

/-!
# Corollary 1.10, geodesics
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Corollary 1.10** (paper.txt:L490-L496, PDF (1.17); tex:L500-L508), `D_h`-geodesics (AUTO-6). -/
theorem cor_1_10_geodesic {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (η : ℝ → ℂ), a ≤ b → ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b) →
      (D (h ω)).len η a b = ENNReal.ofReal ((D (h ω)).1 (η a, η b)) →
      dimH (η '' Icc a b) ≤ ENNReal.ofReal (xiGamma γ * (Q γ - xiGamma γ +
        Real.sqrt (xiGamma γ ^ 2 - 2 * Q γ * xiGamma γ + 4))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.cor_1_10_geodesic hγ0 hγ2 hD P hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
