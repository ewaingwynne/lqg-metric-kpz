/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Internal.WorstCase.QuantumThm
import LQGMetricKPZ.Internal.KPZ.DimUniv

/-!
# Provider for `LQGMetricKPZ.thm_1_8_quantum`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_8_quantum.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The first conjunct is `thm_1_8_quantum_lt` (worst-case argument of §4); the second conjunct is
`ae_forall_dimQ_le_dGamma` (upper half of Corollary 1.7).
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- **Theorem 1.8**, PDF (1.14): upper bound for the quantum dimension (provider). -/
theorem thm_1_8_quantum {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      (dimH X < ENNReal.ofReal (2 - γ ^ 2 / 2) →
        dimQ (D (h ω)) X ≤ ENNReal.ofReal ((dimH X).toReal /
          (xiGamma γ * (Q γ - Real.sqrt (4 - 2 * (dimH X).toReal))))) ∧
      (ENNReal.ofReal (2 - γ ^ 2 / 2) ≤ dimH X → dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ)) := by
  filter_upwards [thm_1_8_quantum_lt hγ0 hγ2 hD P hh, ae_forall_dimQ_le_dGamma hγ0 hγ2 hD P hh]
    with ω h1 h2 X hX
  exact ⟨h1 X hX, fun _ => h2 X⟩

end LQGMetricKPZ.Internal

end
