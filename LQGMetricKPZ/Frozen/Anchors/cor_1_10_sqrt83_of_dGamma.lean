/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Internal.Anchors.cor_1_10_sqrt83_of_dGamma

/-!
# Corollary 1.10 at γ = √(8/3), conditional on d_{√(8/3)} = 4 (R3)
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ

/-- **Corollary 1.10**, value at `γ = √(8/3)` (paper.txt:L503-L506; tex:L512-L513; R3: conditional on
`d_{√(8/3)} = 4`). -/
theorem cor_1_10_sqrt83_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (η : ℝ → ℂ), a ≤ b → ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b) →
      (D (h ω)).len η a b ≠ ⊤ →
      dimH (η '' Icc a b) ≤ ENNReal.ofReal ((4 + Real.sqrt 15) / 6) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGMetricKPZ.Internal.cor_1_10_sqrt83_of_dGamma hd hD P hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGMetricKPZ

end
-- FROZEN_ANCHOR_SUFFIX_END
