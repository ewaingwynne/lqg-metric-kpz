/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Internal.Cor.Main

/-!
# Provider for `LQGMetricKPZ.cor_1_10_sqrt83_of_dGamma`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/cor_1_10_sqrt83_of_dGamma.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.cor_1_10_sqrt83_of_dGamma`. -/
theorem cor_1_10_sqrt83_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4)
    {D : DistC → ContMetric} (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (η : ℝ → ℂ), a ≤ b → ContinuousOn ((D (h ω)).pt ∘ η) (Icc a b) →
      (D (h ω)).len η a b ≠ ⊤ →
      dimH (η '' Icc a b) ≤ ENNReal.ofReal ((4 + Real.sqrt 15) / 6) := by
  have hγ0 : 0 < Real.sqrt (8 / 3) := by positivity
  have hγ2 : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  filter_upwards [Cor.cor_1_10_core hγ0 hγ2 hD P hh] with ω hω a b η hab hc hL
  have := hω a b η hab hc hL
  rwa [Cor.hfun_one_sqrt83 hd] at this

end LQGMetricKPZ.Internal

end
