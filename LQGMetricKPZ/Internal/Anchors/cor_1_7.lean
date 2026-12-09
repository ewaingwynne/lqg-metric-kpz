/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.cor_1_7`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/cor_1_7.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.cor_1_7`. -/
theorem cor_1_7 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) univ = ENNReal.ofReal (dGamma γ) ∧
      dimQ (D (h ω)) (thickPts (fun ε z => H ε z ω) γ) = ENNReal.ofReal (dGamma γ) :=
  Final.cor_1_7_of_lower hγ0 hγ2 hD P hh hH
    (thick_lower_ae_gffPlusCont hh hH MeasurableSet.univ ⟨by linarith, hγ2.le⟩)

end LQGMetricKPZ.Internal

end
