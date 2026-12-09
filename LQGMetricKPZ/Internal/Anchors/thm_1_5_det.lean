/-
KPZ formulas for the Liouville quantum gravity metric (Gwynne–Pfeffer, arXiv:1905.11790):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Final.Hook

/-!
# Provider for `LQGMetricKPZ.thm_1_5_det`

Implementation module for the frozen anchor `LQGMetricKPZ/Frozen/Anchors/thm_1_5_det.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGMetricKPZ.Internal

/-- Provider for `LQGMetricKPZ.thm_1_5_det`. -/
theorem thm_1_5_det {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {X : Set ℂ}
    (hX : MeasurableSet X) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α) ≠ ⊤ ∧
      (dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α)).toReal =
        (xiGamma γ * (Q γ - α))⁻¹ * max ((dimH X).toReal - α ^ 2 / 2) 0 :=
  Final.thm_1_5_det_of_lower hγ0 hγ2 hD P hh hH hX hα
    (thick_lower_ae_gffPlusCont hh hH hX hα)

end LQGMetricKPZ.Internal

end
